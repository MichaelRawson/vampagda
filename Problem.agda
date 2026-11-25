-- Extract a goal and a list of hints into an SMT problem.
--
-- Every symbol gets an opaque name (zs sorts, zf functions, za hints,
-- zk/zh variables/premises of the goal).  The problem remembers which
-- term each name stands for, so a proof over the opaque names can be
-- applied back to these terms.  The prefixes avoid the names that
-- isinglass uses in its proofs (fN, xN, hN, R, g).
--
-- The fragment: hints and goal are  ∀ xs → s₁ ≡ t₁ → … → s ≡ t.
--
-- Macros (Vampire has by-vampire, which runs the provers itself):
--
--   smt-problem goal hints   the problem as a String, e.g. for C-c C-n
--   vampire-problem hints    in a hole: fails with the problem, the terms
--                            of its symbols and how to prove it by hand
--   apply-proof p hints      in a hole: a proof p of the problem (pasted
--                            or imported) applied to these terms
module Problem where

open import Reflection hiding (_>>=_; pure; _>>_)
open import Reflection.AST.Term as T using ()
open import Reflection.AST.DeBruijn using (strengthenBy; weaken; _∈FV_)
open import Reflection.AST.Show using (showTerm)
open import Reflection.TCM.Instances
open import Agda.Builtin.Reflection using (Visibility)

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Data.List as L using (List; []; _∷_; [_])
open import Data.String as S using (String)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Unit
open import Data.Bool as 𝔹 using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (any; all)
open import Function using (case_of_; _∘_)

open import Effect.Monad
open RawMonad {{...}}

open import Smt hiding (Arg)

-- the lemmas that constructors are distinct end in ⊥, and isinglass uses
-- them by ⊥-elim: proofs, as text, need both in scope where they are
-- checked
open import Data.Empty public using (⊥; ⊥-elim)

private variable
  A B : Set

mapM : (A → TC B) → List A → TC (List B)
mapM f [] = return []
mapM f (x ∷ xs) = _∷_ <$> f x <*> mapM f xs

-- isinglass binds the steps of a proof by letp, not let: Agda does not
-- unfold a definition, so each step is checked once and stays shared,
-- where a let is substituted into every use.  Proofs need it in scope.
letp : A → (A → B) → B
letp a k = k a


------------------------------------------------------------------------
-- Hints: a list of terms of arbitrary types (a tuple would need its
-- dependent codomain inferred, which blocks the macro).  Macros take
-- them as Hints, not as Term, so that [] and _∷_ are resolved even when
-- the constructors of List are in scope; quoteTC gives the terms back.

infixr 5 _∷_
data Hints : Set₁ where
  [] : Hints
  _∷_ : A → Hints → Hints

-- The terms of the hints.  The spine of the list is reduced one cons at a
-- time, so that a list defined elsewhere is seen through, but the hints
-- themselves are not (a lemma stays its name).  The recursion goes through
-- reduce, so it is not structural; the length of the list, normalised
-- first, bounds it, and tells a list from something else.

length : Hints → ℕ
length [] = 0
length (_ ∷ hs) = suc (length hs)

hint-terms : Hints → TC (List Term)
hint-terms hints = quoteTC (length hints) >>= normalise >>= λ where
    (lit (nat n)) → quoteTC hints >>= go n
    _ → quoteTC hints >>= λ t →
      typeError (strErr "expected the hints as a list, h₁ ∷ h₂ ∷ [] or a name defined as one, but got " ∷ termErr t ∷ [])
  where
    go : ℕ → Term → TC (List Term)
    go zero _ = return []
    go (suc n) t = reduce t >>= λ where
      (con (quote Hints._∷_) (_ ∷ arg _ h ∷ arg _ hs ∷ [])) → (h ∷_) <$> go n hs
      _ → return []


------------------------------------------------------------------------
-- The table: which term each SMT symbol stands for

Table = List (Term × String)

name-all : String → ℕ → List Term → Table
name-all p n [] = []
name-all p n (k ∷ ks) = (k , p S.++ show n) ∷ name-all p (suc n) ks

infix 4 _∈_
_∈_ : Term → List Term → Bool
k ∈ ks = any (λ k′ → does (k′ T.≟ k)) ks

-- add a key unless it is already there, keeping the order of occurrence
add : Term → List Term → List Term
add k ks = if k ∈ ks then ks else ks L.++ [ k ]

sym-of : Table → Term → TC String
sym-of [] k = typeError (strErr "unknown symbol " ∷ termErr k ∷ [])
sym-of ((k′ , s) ∷ tb) k = if does (k′ T.≟ k) then return s else sym-of tb k

pattern ≡-type A x y = def (quote _≡_) (_ ∷ arg _ A ∷ arg _ x ∷ arg _ y ∷ [])

-- a literal n of ℕ is suc (… zero), so these are its symbols
zero-key suc-key : Term
zero-key = con (quote ℕ.zero) []
suc-key = con (quote ℕ.suc) []

-- types and functions cannot be arguments of an SMT function
higher : Type → Bool
higher (pi _ _) = true
higher (agda-sort _) = true
higher _ = false

-- A term under d variables bound in the formula, moved to the
-- context of the macro; it must not mention the bound variables.
closed : ℕ → Term → TC Term
closed d t with strengthenBy d t
... | just t′ = return t′
... | nothing = typeError (strErr "depends on a variable bound in the formula: "
                          ∷ strErr (showTerm t) ∷ [])

closed-sort : ℕ → Type → TC Term
closed-sort d a = if higher a
  then typeError (strErr "not a first-order sort: " ∷ strErr (showTerm a) ∷ [])
  else closed d a


------------------------------------------------------------------------
-- Splitting applications into a symbol and its arguments
--
-- An application  h a₁ … aₙ  (h a constant, constructor or variable of
-- the context) is split into parameters a₁ … aⱼ and the arguments
-- aⱼ₊₁ … aₙ of the SMT symbol.  Walking the type of h,
--   (x : A) → B     forces aᵢ to be a parameter if it is hidden or
--                   instance, if x occurs in B, or if A is a Π or a sort
-- and aⱼ is the last forced argument (j = 0 if there is none).  The key
-- of the symbol is  h a₁ … aⱼ;  it must not mention variables bound in
-- the formula.  So
--
--   Grp._∙_ G x y    is   zf0 x y      with key  Grp._∙_ G
--   map {A} {B} f xs is   zf1 xs       with key  map {A} {B} f
--   _+_ x y          is   zf2 x y      with key  var _+_  (module parameter)
--   X.h 3 V x        is   zf3 x        with key  X.h 3 V  (X.h : (A : ℕ) (B : Set) → B → B)
--
-- Being closed is not the criterion: in  inv ze  the argument ze is
-- closed, but it must stay an argument of inv.

head-type : ℕ → Term → TC Type
head-type d (def f _) = getType f
head-type d (con c _) = getType c
head-type d (var i _) = if i <ᵇ d
  then typeError (strErr "applied variable bound in the formula" ∷ [])
  else inferType (var (i ∸ d) [])
head-type d t = typeError (strErr "cannot translate the term " ∷ strErr (showTerm t) ∷ [])

apply : Term → List (Arg Term) → Term
apply (def f _) as = def f as
apply (con c _) as = con c as
apply (var i _) as = var i as
apply t _ = t

-- the key, and for each argument whether it is an argument of the symbol
split-app : ℕ → Term → List (Arg Term) → TC (Term × List Bool)
split-app d h as = do
    ty ← head-type d h >>= normalise
    let ps = upto-last (forced ty as)
    k ← closed d (apply h (keep ps as))
    return (k , L.map 𝔹.not ps)
  where
    -- the argument must be a parameter
    forced : Type → List (Arg Term) → List Bool
    forced (pi (arg (arg-info visible _) a) (abs _ b)) (_ ∷ as) =
      ((0 ∈FV b) 𝔹.∨ higher a) ∷ forced b as
    forced (pi _ (abs _ b)) (_ ∷ as) = true ∷ forced b as
    forced _ as = L.map (λ _ → false) as

    -- everything up to the last forced argument is a parameter
    upto-last : List Bool → List Bool
    upto-last [] = []
    upto-last (p ∷ ps) = let ps′ = upto-last ps in (p 𝔹.∨ any (λ p → p) ps′) ∷ ps′

    keep : List Bool → List (Arg Term) → List (Arg Term)
    keep (true ∷ ps) (x ∷ as) = x ∷ keep ps as
    keep _ _ = []

-- the result of a predicate, in place of a sort: Set, its type in Agda
-- (Bool in SMT)
prop : Term
prop = agda-sort (Sort.lit 0)

-- argument sorts and result sort of a symbol, from the type of its key; a
-- predicate, into Set, has the result prop
signature : Term → TC (List Term × Term)
signature k = inferType k >>= normalise >>= go 0
  where
    -- under n non-dependent binders
    go : ℕ → Type → TC (List Term × Term)
    go n (pi (arg (arg-info visible _) a) (abs _ b)) =
      if 0 ∈FV b then typeError (strErr "dependent symbol " ∷ termErr k ∷ []) else do
        a ← closed n a
        as , r ← go (suc n) b
        return (a ∷ as , r)
    go n r = if does (r T.≟ prop) then return ([] , prop)
      else if higher r
      then typeError (strErr "not first-order: " ∷ termErr k ∷ [])
      else ([] ,_) <$> closed n r


------------------------------------------------------------------------
-- Reading formulas
--
-- A formula is read once, into a tree whose leaves are keys, the terms
-- its symbols stand for: its keys are collected from the tree, named,
-- and the tree is then renamed to SMT over the names.

-- a term or a sort over keys
data KExp : Set where
  kvar : String → KExp               -- a variable bound in the formula
  kapp : Term → List KExp → KExp     -- a function symbol applied
  keq : Term → KExp → KExp → KExp    -- an equation, at a sort
  ksort : Term → KExp                -- a sort, of a variable

lookup-var : List String → ℕ → TC String
lookup-var (x ∷ xs) zero = return x
lookup-var (x ∷ xs) (suc n) = lookup-var xs n
lookup-var [] _ = typeError (strErr "wrong de Bruijn index" ∷ [])

-- bs: names of the variables bound in the formula, innermost first
read-args : List String → List Bool → List (Arg Term) → TC (List KExp)

read-app : List String → Term → List (Arg Term) → TC KExp
read-app bs h as = do
  k , fl ← split-app (L.length bs) h as
  kapp k <$> read-args bs fl as

read-term : List String → Term → TC KExp
read-term bs t@(var i as) = if (i <ᵇ L.length bs) 𝔹.∧ L.null as
  then kvar <$> lookup-var bs i
  else read-app bs t as
read-term bs t@(def f as) = read-app bs t as
read-term bs t@(con c as) = read-app bs t as
read-term bs (lit (nat n)) = return (nat-exp n)
  where
    nat-exp : ℕ → KExp
    nat-exp zero = kapp zero-key []
    nat-exp (suc n) = kapp suc-key [ nat-exp n ]
read-term _ t = typeError (strErr "cannot translate the term " ∷ strErr (showTerm t) ∷ [])

read-args bs (true ∷ fl) (arg _ t ∷ as) = _∷_ <$> read-term bs t <*> read-args bs fl as
read-args bs (_ ∷ fl) (_ ∷ as) = read-args bs fl as
read-args bs _ _ = return []

read-eq : List String → Type → Term → Term → TC KExp
read-eq bs A x y = keq <$> closed-sort (L.length bs) A <*> read-term bs x <*> read-term bs y

-- An atom: a symbol applied to at least one argument of it, a predicate
-- (P x, x ≡ y aside) rather than a sort (List A, whose argument is a type)
atom? : ℕ → Type → TC Bool
atom? d t@(def _ as) = catchTC ((λ (_ , fl) → any (λ b → b) fl) <$> split-app d t as) (return false)
atom? d t@(var _ as) = catchTC ((λ (_ , fl) → any (λ b → b) fl) <$> split-app d t as) (return false)
atom? _ _ = return false

-- A binder of a formula is either a variable of some sort or a premise
data Kind : Set where
  sorted premise : Kind

same-kind : Kind → Kind → Bool
same-kind sorted sorted = true
same-kind premise premise = true
same-kind _ _ = false

-- ∀ xs → premises → x ≡ y: its binders in order, with their kinds and
-- their sorts or equations, and its conclusion; over keys (E = KExp) or
-- over names (E = Exp)
record Formula′ (E : Set) : Set where
  field
    binders : List (String × Kind × E)
    conclusion : E

KFormula = Formula′ KExp
Formula = Formula′ Exp

-- the binders of a kind
of-kind : {A : Set} → Kind → List (String × Kind × A) → List (String × A)
of-kind k = L.map (λ (x , _ , a) → x , a) ∘ L.filterᵇ (λ (_ , k′ , _) → same-kind k k′)

vars premises : Formula → List Binder
vars = of-kind sorted ∘ Formula′.binders
premises = of-kind premise ∘ Formula′.binders

-- The binders of ∀ xs → premises → conclusion, in order: variables get
-- names from `vname`, premises from `pname`.  A premise is an equation,
-- or an atom whose binder does not occur later (if it does, the atom is a
-- dependent sort, which closed-sort rejects).
formula-binders : (vname pname : ℕ → String) → Type → TC (List (String × Kind))
formula-binders vname pname = go 0 0 0
  where
    go : ℕ → ℕ → ℕ → Type → TC (List (String × Kind))
    go d v p (pi (arg _ (≡-type _ _ _)) (abs _ b)) = ((pname p , premise) ∷_) <$> go (suc d) v (suc p) b
    go d v p (pi (arg _ a) (abs _ b)) = do
      at ← atom? d a
      if at 𝔹.∧ 𝔹.not (0 ∈FV b)
        then ((pname p , premise) ∷_) <$> go (suc d) v (suc p) b
        else ((vname v , sorted) ∷_) <$> go (suc d) (suc v) p b
    go _ _ _ _ = return []

-- ∀ xs → premises → conclusion, where premises and the conclusion are
-- equations or atoms
read-formula : (vname pname : ℕ → String) → Type → TC KFormula
read-formula vname pname ty = formula-binders vname pname ty >>= λ ns → go [] ns ty
  where
    -- an equation or an atom, under the binders bs
    proposition : List String → Type → TC KExp
    proposition bs (≡-type A x y) = read-eq bs A x y
    proposition bs t = atom? (L.length bs) t >>= λ where
      true → read-term bs t
      false → typeError (strErr "expected an equation or an atom, found " ∷ termErr t ∷ [])

    -- under the binders bs, with the names and kinds ns of the ones to come
    go : List String → List (String × Kind) → Type → TC KFormula
    go bs ((n , premise) ∷ ns) (pi (arg _ a) (abs _ b)) = do
      e ← proposition bs a
      f ← go (n ∷ bs) ns b
      return (record f { binders = (n , premise , e) ∷ Formula′.binders f })
    go bs ((n , sorted) ∷ ns) (pi (arg _ a) (abs _ b)) = do
      s ← closed-sort (L.length bs) a
      f ← go (n ∷ bs) ns b
      return (record f { binders = (n , sorted , ksort s) ∷ Formula′.binders f })
    go bs [] t = (λ e → record { binders = [] ; conclusion = e }) <$> proposition bs t
    go _ _ t = typeError (strErr "expected ∀ xs → premises → conclusion, found " ∷ termErr t ∷ [])

-- The sorts and functions of formulas, added to (ss , fs) in the order of
-- occurrence
keys-exps : List KExp → List Term × List Term → List Term × List Term

keys-exp : KExp → List Term × List Term → List Term × List Term
keys-exp (kvar _) acc = acc
keys-exp (kapp k es) (ss , fs) = keys-exps es (ss , add k fs)
keys-exp (keq A x y) acc = let ss , fs = keys-exp y (keys-exp x acc) in add A ss , fs
keys-exp (ksort s) (ss , fs) = add s ss , fs

keys-exps [] acc = acc
keys-exps (e ∷ es) acc = keys-exps es (keys-exp e acc)

keys-formula : KFormula → List Term × List Term → List Term × List Term
keys-formula f acc = keys-exp (Formula′.conclusion f)
                              (L.foldl (λ acc (_ , _ , e) → keys-exp e acc) acc (Formula′.binders f))

-- Renaming over the names of the table, which has every key of the
-- formula: they were collected from it
name-of : Table → Term → String
name-of [] _ = "?"
name-of ((k′ , s) ∷ tb) k = if does (k′ T.≟ k) then s else name-of tb k

smt-exps : Table → List KExp → List Exp

smt-exp : Table → KExp → Exp
smt-exp tb (kvar x) = var x
smt-exp tb (kapp k es) = call (name-of tb k) (smt-exps tb es)
smt-exp tb (keq _ x y) = call "=" (smt-exp tb x ∷ smt-exp tb y ∷ [])
smt-exp tb (ksort s) = const (name-of tb s)

smt-exps tb [] = []
smt-exps tb (e ∷ es) = smt-exp tb e ∷ smt-exps tb es

smt-formula : Table → KFormula → Formula
smt-formula tb f = record { binders = L.map (λ (x , k , e) → x , k , smt-exp tb e) (Formula′.binders f)
                          ; conclusion = smt-exp tb (Formula′.conclusion f) }

-- the names of the binders of hints and of the goal
hint-var hint-premise goal-var goal-premise : ℕ → String
hint-var i = "zb" S.++ show i
hint-premise i = "zp" S.++ show i
goal-var i = "zk" S.++ show i
goal-premise i = "zh" S.++ show i

-- Premises p₁ … pₙ and the conclusion e give (or (not p₁) … (not pₙ) e):
-- one clause, which Vampire need not flatten (a step between formulas,
-- which isinglass leaves as a hole)
implication : Formula → Exp
implication f with premises f
... | [] = Formula′.conclusion f
... | ps = call "or" (L.map (λ (_ , p) → call "not" (p ∷ [])) ps L.++ [ Formula′.conclusion f ])


------------------------------------------------------------------------
-- Formulas and types as Agda text: the type of the proofs of a problem,
-- over its opaque names, is
--
--   (zs0 : Set) → (zf0 : zs0 → zs0 → zs0) → … → (za0 : ∀ (zb0 : zs0) → …) → …
--     → (zk0 : zs0) → … → (zh0 : …) → … → conclusion
--
-- Printing is safe here: the names are ours, not Agda's.

agda-exps : List Exp → List String
-- the parts of an implication, (or (not p₁) … e)
agda-arrows : List Exp → List String

agda-exp : Exp → String
agda-exp (var x) = x
agda-exp (const x) = x
agda-exp (call "=" (a ∷ b ∷ [])) = agda-exp a S.++ " ≡ " S.++ agda-exp b
agda-exp (call "or" es) = "(" S.++ S.intersperse " → " (agda-arrows es) S.++ ")"
agda-exp (call f []) = f
agda-exp (call f es) = "(" S.++ S.unwords (f ∷ agda-exps es) S.++ ")"

agda-exps [] = []
agda-exps (e ∷ es) = agda-exp e ∷ agda-exps es

agda-arrows [] = []
agda-arrows (call "not" (p ∷ []) ∷ es) = agda-exp p ∷ agda-arrows es
agda-arrows (e ∷ es) = agda-exp e ∷ agda-arrows es

agda-forall : List Binder → Exp → String
agda-forall [] e = agda-exp e
agda-forall vs e = "∀ " S.++ S.unwords (L.map (λ (x , t) → "(" S.++ x S.++ " : " S.++ agda-exp t S.++ ")") vs)
                   S.++ " → " S.++ agda-exp e

arrows : List String → String
arrows = S.intersperse " → "

-- the type of a hint
hint-type : Formula → String
hint-type f = agda-forall (vars f) (implication f)


------------------------------------------------------------------------
-- The problem

-- A proof of the problem is a closed term over its binders: the
-- sorts, functions and hints, then the variables and premises of the
-- goal.  `keys` are the first three, with the terms they stand for, and
-- `goal` the binders of the goal, in the order of the goal; each with its
-- name and its type as Agda text.
record Problem : Set where
  field
    smt : List Smt
    keys : List (Term × String × String)
    goal : List (String × Kind × String)
    conclusion : String

-- the binders of the proofs, with their types
proof-binders : Problem → List (String × String)
proof-binders p = L.map proj₂ keys L.++ of-kind sorted goal L.++ of-kind premise goal
  where open Problem p

proof-type : Problem → String
proof-type p = S.concat (L.map (λ (x , t) → "(" S.++ x S.++ " : " S.++ t S.++ ") → ") (proof-binders p))
               S.++ Problem.conclusion p

------------------------------------------------------------------------
-- Datatypes
--
-- A sort that is a datatype without parameters or indices, whose
-- constructors take sorts, is declared to Vampire as one, with all its
-- constructors, and all such datatypes together, so that they may refer
-- to each other:  (declare-datatypes ((zs1 0)) (((zf0) (zf1 (zf1-sel0 zs1))))).
-- Vampire then reasons about it by its rules for term algebras, and
-- isinglass translates those by lemmas that the proof takes after each
-- constructor with arguments, named after it:  zf1-injI  is its
-- injectivity in its argument I, and  zf1-cong  its congruence,
--
--   zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0
--   zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0
--
-- proved here by pattern lambdas on refl.  Agda infers the sorts of the
-- variables from the constructor, bound before.

-- a function symbol: its key, the sorts of its arguments, and its result sort
Function = Term × List Term × Term

-- a datatype: its sort and its constructors
Datatype = Term × List Function

-- the constructors of a sort, if it is such a datatype
constructors-of : Term → TC (Maybe (List Function))
constructors-of k@(def D []) = catchTC (do
    data-type 0 cs ← getDefinition D
      where _ → return nothing
    just <$> mapM constructor-of cs)
  (return nothing)
  where
    constructor-of : Name → TC Function
    constructor-of c = do
      as , r ← signature (con c [])
      if does (r T.≟ k) then return (con c [] , as , r)
        else typeError (strErr "an indexed constructor" ∷ [])
constructors-of _ = return nothing

-- The lemmas of a constructor n with k arguments, with their names and types,
--   λ { x₀ … xₖ₋₁ y₀ … yₖ₋₁ refl → refl }   and   λ { x₀ … yₖ₋₁ refl … refl → refl }
-- The pattern lambdas need no types: fill checks them against the binders.
constructor-lemmas : String → ℕ → List (Term × String × String)
constructor-lemmas n zero = []
constructor-lemmas n k =
  L.map (λ i → refls 1 , n S.++ "-inj" S.++ show i , foralls S.++ eq cx cy S.++ " → " S.++ eq (x i) (y i)) (L.upTo k)
  L.++ [ refls k , n S.++ "-cong" , foralls S.++ S.concat (L.map (λ i → eq (x i) (y i) S.++ " → ") (L.upTo k)) S.++ eq cx cy ]
  where
    x y : ℕ → String
    x i = "zb" S.++ show i
    y i = "zc" S.++ show i
    eq : String → String → String
    eq a b = a S.++ " ≡ " S.++ b
    foralls cx cy : String
    foralls = "∀ " S.++ S.unwords (L.map x (L.upTo k) L.++ L.map y (L.upTo k)) S.++ " → "
    cx = S.unwords (n ∷ L.map x (L.upTo k))
    cy = S.unwords (n ∷ L.map y (L.upTo k))
    -- λ { x₀ … xₖ₋₁ y₀ … yₖ₋₁ refl … refl → refl }, with r refls
    refls : ℕ → Term
    refls r = pat-lam [ Clause.clause (L.map (λ j → "x" S.++ show j , vArg unknown) (L.upTo (k Data.Nat.+ k)))
                          (L.map (λ j → vArg (Pattern.var (k Data.Nat.+ k ∸ suc j))) (L.upTo (k Data.Nat.+ k))
                           L.++ L.replicate r (vArg (Pattern.con (quote refl) [])))
                          (con (quote refl) []) ] []

-- The lemmas that the constructors cs of a datatype (names, and numbers of
-- arguments) are distinct, for each order of each pair, with their names
-- and types:  c-d-dist : ∀ zb0 … zc0 … → c zb0 … ≡ d zc0 … → ⊥,  proved
-- by  λ { x₀ … xₙ₋₁ () }.
distinctness-lemmas : List (String × ℕ) → List (Term × String × String)
distinctness-lemmas cs =
  L.concatMap (λ (c , j) → L.concatMap (λ (d , k) → if does (c S.≟ d) then [] else [ lemma c j d k ]) cs) cs
  where
    -- λ { x₀ … xₙ₋₁ () }
    impossible : ℕ → Term
    impossible n = pat-lam [ Clause.absurd-clause (L.map (λ i → "x" S.++ show i , vArg unknown) (L.upTo n) L.++ [ "e" , vArg unknown ])
                           (L.map (λ i → vArg (Pattern.var (n ∸ i))) (L.upTo n) L.++ [ vArg (Pattern.absurd 0) ]) ] []

    lemma : String → ℕ → String → ℕ → Term × String × String
    lemma c j d k = impossible (j Data.Nat.+ k) , c S.++ "-" S.++ d S.++ "-dist"
                  , foralls S.++ S.unwords (c ∷ xs) S.++ " ≡ " S.++ S.unwords (d ∷ ys) S.++ " → ⊥"
      where
        xs ys : List String
        xs = L.map (λ i → "zb" S.++ show i) (L.upTo j)
        ys = L.map (λ i → "zc" S.++ show i) (L.upTo k)
        foralls : String
        foralls = if L.null (xs L.++ ys) then "" else "∀ " S.++ S.unwords (xs L.++ ys) S.++ " → "

------------------------------------------------------------------------
-- The clauses of defined functions, as hints
--
-- A function defined by clauses, say  _+_  with  suc n + m = suc (n + m),
-- is unfolded in the goal and the hints by normalisation, but Vampire can
-- build new instances of its left-hand sides, so each clause is also a
-- hint:  ∀ n m → suc n + m ≡ suc (n + m),  proved by refl.  The type is
-- built from the clause, not normalised (which would make it trivial), but
-- its right-hand side is.  A clause that does not hold by refl (a
-- catch-all clause, which only holds where the ones before it do not
-- match) is left out.

-- a pattern as the term it matches
pattern-term : Pattern → Maybe Term
pattern-args : List (Arg Pattern) → Maybe (List (Arg Term))
pattern-term (Pattern.con c ps) = Data.Maybe.map (con c) (pattern-args ps)
pattern-term (Pattern.var x) = just (var x [])
pattern-term (Pattern.dot t) = just t
pattern-term (Pattern.lit l) = just (lit l)
pattern-term _ = nothing
pattern-args [] = just []
pattern-args (arg i p ∷ ps) with pattern-term p | pattern-args ps
... | just t | just ts = just (arg i t ∷ ts)
... | _ | _ = nothing

-- in the context of a clause's telescope, outermost first
in-telescope : T.Telescope → TC A → TC A
in-telescope [] m = m
in-telescope ((x , a) ∷ tel) m = extendContext x a (in-telescope tel m)

visibility-of : Arg Type → Visibility
visibility-of (arg (arg-info v _) _) = v

-- the hint of a clause of f, if it holds by refl
clause-hint : Name → Clause → TC (List (Term × Type))
clause-hint f (Clause.clause tel ps rhs) with pattern-args ps
... | nothing = return []
... | just args = catchTC (do
      rhs ← in-telescope tel (normalise rhs)
      let eq = def (quote _≡_) (hArg unknown ∷ hArg unknown ∷ vArg (def f args) ∷ vArg rhs ∷ [])
      ty ← checkType (L.foldr (λ (x , a) t → pi a (abs x t)) eq tel) (agda-sort (Sort.lit 0))
      pf ← checkType (L.foldr (λ (x , a) t → lam (visibility-of a) (abs x t)) (con (quote refl) []) tel) ty
      return [ pf , ty ])
    (return [])
clause-hint f _ = return []


-- the hints of the clauses of a function key  f
clause-hints : Term → TC (List (Term × Type))
clause-hints (def f []) = do
  function cs ← getDefinition f
    where _ → return []
  L.concat <$> mapM (clause-hint f) cs
clause-hints _ = return []

-- The symbols of a problem grow until nothing is new: a new function
-- brings its clauses and the sorts of its signature, and a new sort, if
-- it is a datatype, its constructors and their sorts.
record Closure : Set where
  constructor closure
  field
    clauses : List (Term × KFormula)  -- clauses as hints, with their types
    datatypes : List Datatype
    sorts functions : List Term
    signatures : List Function      -- of the functions seen so far

-- Each round adds new keys, and they come from a finite set: clauses only
-- of bare names, constructors only of datatypes without parameters, and
-- the sorts of their signatures, all written in the files checked.  So a
-- fixed point is reached; Agda cannot see it, as the keys come from
-- getDefinition.  Datatypes with parameters would break this: for
--   data T (A : Set) : Set where
--     leaf : A → T A
--     node : T (A × A) → T A
-- the sorts T A, T (A × A), T ((A × A) × (A × A)), … never end.
{-# TERMINATING #-}
close : List Term → Closure → TC Closure
close done c@(closure chs dts ss fs sigs) = do
  let new = L.filterᵇ (λ k → 𝔹.not (k ∈ done)) (fs L.++ ss)
  if L.null new then return c else do
    -- clauses, outside the fragment left out as they are not needed
    chs′ ← L.concat <$> (L.concat <$> mapM clause-hints new >>= mapM read-clause)
    let ss , fs′ = L.foldr (keys-formula ∘ proj₂) (ss , fs) chs′
    sigs′ ← mapM (λ f → (f ,_) <$> signature f) (L.filterᵇ (_∈ fs) new)
    found ← mapM (λ s → (s ,_) <$> constructors-of s) new
    let dts′ = L.concatMap (λ where (s , just cs) → [ s , cs ] ; _ → []) found
    let ss = L.foldl (λ ss (_ , as , r) → L.foldl (λ ss a → add a ss) (add-sort r ss) as) ss
                     (sigs′ L.++ L.concatMap proj₂ dts′)
    close (done L.++ new) (closure (chs L.++ chs′) (dts L.++ dts′) ss fs′ (sigs L.++ sigs′))
  where
    -- the result of a predicate is no sort
    add-sort : Term → List Term → List Term
    add-sort r ss = if does (r T.≟ prop) then ss else add r ss

    read-clause : Term × Type → TC (List (Term × KFormula))
    read-clause (pf , ty) =
      catchTC ((λ f → [ pf , f ]) <$> read-formula hint-var hint-premise ty) (return [])

-- The symbols of a goal and hints: the goal and the hints with the
-- clauses of the functions, read, the sorts that are not datatypes, the
-- datatypes, and the functions that are not their constructors
record Symbols : Set where
  field
    goal : KFormula
    hints : List Term
    hint-formulas : List KFormula
    plain-sorts : List Term
    datatypes : List Datatype
    functions : List Function

symbols : Type → List Term → TC Symbols
symbols goal hs = do
  g ← read-formula goal-var goal-premise goal
  hfs ← mapM (λ h → inferType h >>= normalise >>= read-formula hint-var hint-premise) hs
  let ss , fs = L.foldr keys-formula ([] , []) (g ∷ hfs)
  closure chs dts ss _ sigs ← close [] (closure [] [] ss fs [])
  let constructors = L.map proj₁ (L.concatMap proj₂ dts)
  return (record { goal = g ; hints = hs L.++ L.map proj₁ chs ; hint-formulas = hfs L.++ L.map proj₂ chs
                 ; plain-sorts = L.filterᵇ (λ s → 𝔹.not (s ∈ L.map proj₁ dts)) ss
                 ; datatypes = dts
                 ; functions = L.filterᵇ (λ (f , _) → 𝔹.not (f ∈ constructors)) sigs })

-- A function symbol, named: its key, name, and the names of its argument
-- and result sorts; the result of a predicate is named Set
Symbol = Term × String × List String × String

-- The symbols, named.  Sorts are named zsN, functions zfN, in the order of
-- the binders of the proofs: the plain sorts, the datatypes, their
-- constructors, the other functions; and the hints zaN.
record Named : Set where
  field
    table : Table
    plain-sorts : Table
    datatypes : List ((Term × String) × List Symbol)
    functions : List Symbol
    hints : Table

naming : Symbols → TC Named
naming sy = do
  let open Symbols sy
  let tb = name-all "zs" 0 (plain-sorts L.++ L.map proj₁ datatypes)
           L.++ name-all "zf" 0 (L.map proj₁ (L.concatMap proj₂ datatypes) L.++ L.map proj₁ functions)
  ps ← mapM (λ s → (s ,_) <$> sym-of tb s) plain-sorts
  dts ← mapM (λ (s , cs) → _,_ <$> ((s ,_) <$> sym-of tb s) <*> mapM (named tb) cs) datatypes
  fs ← mapM (named tb) functions
  return (record { table = tb ; plain-sorts = ps ; datatypes = dts ; functions = fs
                 ; hints = name-all "za" 0 hints })
  where
    named : Table → Function → TC Symbol
    named tb (k , as , r) = do
      n ← sym-of tb k
      as ← mapM (sym-of tb) as
      r ← if does (r T.≟ prop) then return "Set" else sym-of tb r
      return (k , n , as , r)

-- The keys, with their names and types, in the order of the binders of
-- the proofs, given the types of the hints: the plain sorts, the
-- datatypes, their constructors, each with its lemmas, and the lemmas that
-- they are distinct, the other functions, and the hints
keys-of : Named → List String → List (Term × String × String)
keys-of nm htys =
  L.map (λ (k , s) → k , s , "Set") (plain-sorts L.++ L.map proj₁ datatypes)
  L.++ L.concatMap (λ (_ , cs) → L.concatMap constructor-keys cs
                                 L.++ distinctness-lemmas (L.map (λ (_ , n , as , _) → n , L.length as) cs)) datatypes
  L.++ L.map symbol-key functions
  L.++ L.zipWith (λ (h , n) ty → h , n , ty) hints htys
  where
    open Named nm
    symbol-key : Symbol → Term × String × String
    symbol-key (k , n , as , r) = k , n , arrows (as L.++ [ r ])

    constructor-keys : Symbol → List (Term × String × String)
    constructor-keys c@(_ , n , as , _) = symbol-key c ∷ constructor-lemmas n (L.length as)

problem : Type → List Term → TC Problem
problem goal hs = do
  sy ← symbols goal hs
  nm ← naming sy
  let open Named nm
  let hfs = L.map (smt-formula table) (Symbols.hint-formulas sy)
  let g = smt-formula table (Symbols.goal sy)
  let smt = L.map (λ (_ , s) → dec-sort s 0) plain-sorts
            L.++ (if L.null datatypes then [] else [ dec-types (L.map (λ ((_ , s) , cs) → s , L.map selectors cs) datatypes) ])
            L.++ L.map dec-symbol functions
            L.++ L.zipWith (λ (_ , n) f → assert n (vars f) (implication f)) hints hfs
            L.++ [ assert-not "zg0" (vars g) (premises g) (Formula′.conclusion g) ]
  return (record { smt = smt ; keys = keys-of nm (L.map hint-type hfs)
                 ; goal = L.map (λ (x , k , e) → x , k , agda-exp e) (Formula′.binders g)
                 ; conclusion = agda-exp (Formula′.conclusion g) })
  where
    -- a constructor and its selectors
    selectors : Symbol → Smt.Arg
    selectors (_ , n , as , _) = n , L.zipWith (λ i a → n S.++ "-sel" S.++ show i , const a) (L.upTo (L.length as)) as

    -- a predicate, of result Set, is a function into Bool
    dec-symbol : Symbol → Smt
    dec-symbol (_ , n , as , r) = let r′ = if does (r S.≟ "Set") then "Bool" else r in
      if L.null as then dec-const n (const r′) else dec-fun n (L.map const as) (const r′)

-- the variables of kind k among the binders bs of the goal, under bs
locals : Kind → List (String × Kind) → List Term
locals k bs = go (L.length bs) bs
  where
    go : ℕ → List (String × Kind) → List Term
    go (suc n) ((_ , k′) ∷ bs) = (if same-kind k k′ then [ var n [] ] else []) L.++ go n bs
    go _ _ = []

-- the problem for a hole
hole-problem : Hints → Term → TC Problem
hole-problem hints hole = do
  goal ← inferType hole >>= normalise
  hs ← hint-terms hints
  problem goal hs

-- t applied to more arguments
apply-to : Term → List Term → TC Term
apply-to (def f as) ts = return (def f (as L.++ L.map vArg ts))
apply-to (var i as) ts = return (var i (as L.++ L.map vArg ts))
apply-to t _ = typeError (strErr "expected a name or a variable, found " ∷ termErr t ∷ [])

-- Fill a hole with a proof pf of a problem, applied to the terms ks of
-- the symbols and hints, and to the goal's binders bs
fill-with : List Term → List (String × Kind) → Term → Term → TC ⊤
fill-with ks bs pf hole = do
  let n = L.length bs
  t ← apply-to (weaken n pf) (L.map (weaken n) ks L.++ locals sorted bs L.++ locals premise bs)
  unify hole (L.foldr (λ (x , _) t → lam visible (abs x t)) t bs)

fill : Problem → Term → Term → TC ⊤
fill p = fill-with (L.map proj₁ (Problem.keys p)) (L.map (λ (x , k , _) → x , k) (Problem.goal p))

macro
  -- The problem as text:  smt-problem (∀ x → x + ze ≡ x) (neutl ∷ [])
  smt-problem : Term → Hints → Term → TC ⊤
  smt-problem goal hints hole = do
    goal ← normalise goal
    hs ← hint-terms hints
    p ← problem goal hs
    unify hole (lit (string (print-prog (Problem.smt p))))

  -- In a hole: fail with the problem and, as comments, the terms its
  -- symbols stand for and how to prove it by hand: Vampire and isinglass
  -- give the body of a definition
  --
  --   proof : (zs0 : Set) → … → conclusion
  --   proof zs0 … =
  --     <the output of  ising vampire agda>
  --
  -- to be used with  apply-proof proof hints.
  vampire-problem : Hints → Term → TC ⊤
  vampire-problem hints hole = do
    p ← hole-problem hints hole
    typeError (strErr (print-prog (Problem.smt p))
               ∷ L.concatMap (λ (k , s , _) → strErr ("\n; " S.++ s S.++ " = ") ∷ termErr k ∷ [])
                             (Problem.keys p)
               L.++ L.map strErr
                 ( "\n;"
                 ∷ "\n; To prove the goal by hand:"
                 ∷ "\n; 1. Save the lines above that start with (declare or (assert as problem.smt2."
                 ∷ "\n; 2. Prove it with Vampire and translate the proof to Agda with isinglass:"
                 ∷ "\n;      vampire --input_syntax smtlib2 -p tptp problem.smt2 | ising --optimise vampire agda"
                 ∷ "\n; 3. Above this definition, add one of any name with the output of 2 indented as its body:"
                 ∷ ("\n;      proof : " S.++ proof-type p)
                 ∷ ("\n;      proof " S.++ S.unwords (L.map proj₁ (proof-binders p)) S.++ " =")
                 ∷ "\n;        <the output of 2>"
                 ∷ "\n;    _≡_, sym, trans, cong and letp (from Problem) must be in scope there."
                 ∷ "\n; 4. Replace vampire-problem by apply-proof, with the same hints:"
                 ∷ "\n;      apply-proof proof hints" ∷ []))

  -- In a hole: apply a proof p of the problem to the terms of its
  -- symbols, the hints and the goal's binders.  p is usually pasted by
  -- hand, or imported.
  apply-proof : Term → Hints → Term → TC ⊤
  -- Only the keys and the goal's binders are needed: the formulas are not
  -- translated, nor the types of the hints made.
  apply-proof pf hints hole = do
    goal ← inferType hole >>= normalise
    hs ← hint-terms hints
    nm ← symbols goal hs >>= naming
    bs ← formula-binders goal-var goal-premise goal
    fill-with (L.map proj₁ (keys-of nm (L.map (λ _ → "") (Named.hints nm)))) bs pf hole

module Test where

  -- top-level postulates
  module Postulates where
    infixl 6 _+_
    postulate
      V : Set
      ze : V
      _+_ : V → V → V
      -_ : V → V
      assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
      neutl : ∀ u → ze + u ≡ u
      negl : ∀ u → (- u) + u ≡ ze

    p : String
    p = smt-problem (∀ u v → u + v ≡ v → u ≡ ze) (neutl ∷ negl ∷ assoc ∷ [])
    _ : p --smt-problem (∀ u v → u + v ≡ v → u ≡ ze) (neutl ∷ negl ∷ assoc ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
          ∷ "(declare-fun zf1 (zs0) zs0)"
          ∷ "(declare-const zf2 zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
          ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(declare-const zk1 zs0)"
          ∷ "(assert (! (= (zf0 zk0 zk1) zk1) :named zh0))"
          ∷ "(assert-not (! (= zk0 zf2) :named zg0))"
          ∷ [] )
    _ = refl

  -- module parameters: the symbols and the hints are variables
  module Params (V : Set) (ze : V) (_+_ : V → V → V) (-_ : V → V)
                (assoc : ∀ x y z → (x + y) + z ≡ x + (y + z))
                (neutl : ∀ x → ze + x ≡ x)
                (negl : ∀ x → (- x) + x ≡ ze) where
    _ : smt-problem (∀ x → - (- x) ≡ x) (neutl ∷ negl ∷ assoc ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
          ∷ "(declare-fun zf1 (zs0) zs0)"
          ∷ "(declare-const zf2 zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
          ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(assert-not (! (= (zf1 (zf1 zk0)) zk0) :named zg0))"
          ∷ [] )
    _ = refl

    postulate
      neg-neg : ∀ x → - (- x) ≡ x

  -- record fields: G is visible, but a parameter
  record Grp : Set₁ where
    infixl 6 _∙_
    field
      V : Set
      ze : V
      _∙_ : V → V → V
      inv : V → V
      assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
      neutl : ∀ x → ze ∙ x ≡ x
      invl : ∀ x → inv x ∙ x ≡ ze

  module Record (G : Grp) where
    open Grp G

    -- inv ze is inv applied to ze, although both are closed
    _ : smt-problem (inv ze ≡ ze) (neutl ∷ invl ∷ assoc ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
          ∷ "(declare-fun zf1 (zs0) zs0)"
          ∷ "(declare-const zf2 zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
          ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
          ∷ "(assert-not (! (= (zf1 zf2) zf2) :named zg0))"
          ∷ [] )
    _ = refl

    -- local variables are constants, local hypotheses are hints
    _ : ∀ x y (e : x ∙ y ≡ ze) → smt-problem (y ∙ x ≡ ze) (e ∷ neutl ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
          ∷ "(declare-const zf1 zs0)"
          ∷ "(declare-const zf2 zs0)"
          ∷ "(declare-const zf3 zs0)"
          ∷ "(assert (! (= (zf0 zf2 zf3) zf1) :named za0))"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf1 zb0) zb0)) :named za1))"
          ∷ "(assert-not (! (= (zf0 zf3 zf2) zf1) :named zg0))"
          ∷ [] )
    _ = λ x y e → refl

    -- a lemma of an applied module: Params.neg-neg (V G) (ze G) …
    open Params V ze _∙_ inv assoc neutl invl using (neg-neg)

    _ : smt-problem (∀ x y → inv x ≡ inv y → x ≡ y) (neg-neg ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0) zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf0 zb0)) zb0)) :named za0))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(declare-const zk1 zs0)"
          ∷ "(assert (! (= (zf0 zk0) (zf0 zk1)) :named zh0))"
          ∷ "(assert-not (! (= zk0 zk1) :named zg0))"
          ∷ [] )
    _ = refl

  -- a phantom parameter before a forced one is a parameter too
  module X (A : ℕ) (B : Set) where
    postulate
      h : B → B
      hh : ∀ x → h (h x) ≡ x

  module Phantom (V : Set) where
    open X 3 V

    _ : smt-problem (∀ x → h (h (h x)) ≡ h x) (hh ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0) zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf0 zb0)) zb0)) :named za0))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(assert-not (! (= (zf0 (zf0 (zf0 zk0))) (zf0 zk0)) :named zg0))"
          ∷ [] )
    _ = refl

  -- map f, map g and map (f ∘ g) are three unary symbols
  module Lists (V : Set) (f g : V → V) where
    open import Data.List using (map)
    open import Data.List.Properties using (map-∘)

    _ : smt-problem (∀ xs → map f (map g xs) ≡ map (f ∘ g) xs) (map-∘ {g = f} {f = g} ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0) zs0)"
          ∷ "(declare-fun zf1 (zs0) zs0)"
          ∷ "(declare-fun zf2 (zs0) zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zb0) (zf1 (zf2 zb0)))) :named za0))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(assert-not (! (= (zf1 (zf2 zk0)) (zf0 zk0)) :named zg0))"
          ∷ [] )
    _ = refl

  -- a predicate (into Set) is a function into Bool; as a premise its
  -- binder is a hypothesis, and it may be the conclusion
  module Predicates where
    postulate
      V : Set
      one : V
      _*_ : V → V → V
      inv : V → V
      NonZero : V → Set
      *-linv : ∀ v → NonZero v → inv v * v ≡ one
      nz-* : ∀ v w → NonZero v → NonZero w → NonZero (v * w)

    _ : smt-problem (∀ x → NonZero x → NonZero (x * x)) (*-linv ∷ nz-* ∷ [])
        ≡ S.intersperse "\n"
          ( "(declare-sort zs0 0)"
          ∷ "(declare-fun zf0 (zs0) Bool)"
          ∷ "(declare-fun zf1 (zs0 zs0) zs0)"
          ∷ "(declare-fun zf2 (zs0) zs0)"
          ∷ "(declare-const zf3 zs0)"
          ∷ "(assert (! (forall ((zb0 zs0)) (or (not (zf0 zb0)) (= (zf1 (zf2 zb0) zb0) zf3))) :named za0))"
          ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0)) (or (not (zf0 zb0)) (not (zf0 zb1)) (zf0 (zf1 zb0 zb1)))) :named za1))"
          ∷ "(declare-const zk0 zs0)"
          ∷ "(assert (! (zf0 zk0) :named zh0))"
          ∷ "(assert-not (! (zf0 (zf1 zk0 zk0)) :named zg0))"
          ∷ [] )
    _ = refl

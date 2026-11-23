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

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Data.List as L using (List; []; _∷_; [_])
open import Data.String as S using (String)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<ᵇ_; _∸_)
open import Data.Nat.Show using (show)
open import Data.Unit
open import Data.Bool as 𝔹 using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (any)
open import Function using (case_of_; _∘_)

open import Effect.Monad
open RawMonad {{...}}

open import Smt hiding (Arg)

private variable
  A B : Set

mapM : (A → TC B) → List A → TC (List B)
mapM f [] = return []
mapM f (x ∷ xs) = _∷_ <$> f x <*> mapM f xs

foldrM : (A → B → TC B) → B → List A → TC B
foldrM f b [] = return b
foldrM f b (x ∷ xs) = foldrM f b xs >>= f x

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

split-hints : Term → List Term
split-hints (con (quote Hints._∷_) (_ ∷ arg _ h ∷ arg _ hs ∷ [])) = h ∷ split-hints hs
split-hints _ = []


------------------------------------------------------------------------
-- The table: which term each SMT symbol stands for

Table = List (Term × String)

lookup-sym : Table → Term → Maybe String
lookup-sym [] t = nothing
lookup-sym ((k , s) ∷ tb) t = if does (k T.≟ t) then just s else lookup-sym tb t

name-all : String → ℕ → List Term → Table
name-all p n [] = []
name-all p n (k ∷ ks) = (k , p S.++ show n) ∷ name-all p (suc n) ks

-- add a key unless it is already there, keeping the order of occurrence
add : Term → List Term → List Term
add k ks = if any (λ k′ → does (k′ T.≟ k)) ks then ks else ks L.++ [ k ]

sym-of : Table → Term → TC String
sym-of tb k with lookup-sym tb k
... | just s = return s
... | nothing = typeError (strErr "unknown symbol " ∷ termErr k ∷ [])

pattern ≡-type A x y = def (quote _≡_) (_ ∷ arg _ A ∷ arg _ x ∷ arg _ y ∷ [])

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

-- argument sorts and result sort of a symbol, from the type of its key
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
    go n r = if higher r
      then typeError (strErr "not first-order: " ∷ termErr k ∷ [])
      else ([] ,_) <$> closed n r


------------------------------------------------------------------------
-- Collecting the symbols of a formula

collect-args : ℕ → List Bool → List (Arg Term) → List Term → TC (List Term)

collect-app : ℕ → Term → List (Arg Term) → List Term → TC (List Term)
collect-app d h as ks = do
  k , fl ← split-app d h as
  collect-args d fl as (add k ks)

collect-term : ℕ → Term → List Term → TC (List Term)
collect-term d t@(var i as) ks = if (i <ᵇ d) 𝔹.∧ L.null as then return ks
                                 else collect-app d t as ks
collect-term d t@(def f as) ks = collect-app d t as ks
collect-term d t@(con c as) ks = collect-app d t as ks
collect-term d t ks = typeError (strErr "cannot translate the term " ∷ strErr (showTerm t) ∷ [])

collect-args d (true ∷ fl) (arg _ t ∷ as) ks = collect-term d t ks >>= collect-args d fl as
collect-args d (_ ∷ fl) (_ ∷ as) ks = collect-args d fl as ks
collect-args d _ _ ks = return ks

-- (sorts , functions) of a formula ∀ xs → premises → x ≡ y
collect-formula : ℕ → Type → List Term × List Term → TC (List Term × List Term)
collect-formula d (≡-type A x y) (ss , fs) = do
  A ← closed-sort d A
  fs ← collect-term d x fs >>= collect-term d y
  return (add A ss , fs)
collect-formula d (pi (arg _ (≡-type A x y)) (abs _ b)) (ss , fs) = do
  A ← closed-sort d A
  fs ← collect-term d x fs >>= collect-term d y
  collect-formula (suc d) b (add A ss , fs)
collect-formula d (pi (arg _ a) (abs _ b)) (ss , fs) = do
  a ← closed-sort d a
  collect-formula (suc d) b (add a ss , fs)
collect-formula _ _ acc = return acc


------------------------------------------------------------------------
-- Translation over the opaque names

lookup-var : List String → ℕ → TC String
lookup-var (x ∷ xs) zero = return x
lookup-var (x ∷ xs) (suc n) = lookup-var xs n
lookup-var [] _ = typeError (strErr "wrong de Bruijn index" ∷ [])

-- bs: names of the variables bound in the formula, innermost first
tr-args : Table → List String → List Bool → List (Arg Term) → TC (List Exp)

tr-app : Table → List String → Term → List (Arg Term) → TC Exp
tr-app tb bs h as = do
  k , fl ← split-app (L.length bs) h as
  call <$> sym-of tb k <*> tr-args tb bs fl as

tr-term : Table → List String → Term → TC Exp
tr-term tb bs t@(var i as) = if (i <ᵇ L.length bs) 𝔹.∧ L.null as
  then Smt.var <$> lookup-var bs i
  else tr-app tb bs t as
tr-term tb bs t@(def f as) = tr-app tb bs t as
tr-term tb bs t@(con c as) = tr-app tb bs t as
tr-term _ _ t = typeError (strErr "cannot translate the term " ∷ strErr (showTerm t) ∷ [])

tr-args tb bs (true ∷ fl) (arg _ t ∷ as) = _∷_ <$> tr-term tb bs t <*> tr-args tb bs fl as
tr-args tb bs (_ ∷ fl) (_ ∷ as) = tr-args tb bs fl as
tr-args tb bs _ _ = return []

tr-eq : Table → List String → Term → Term → TC Exp
tr-eq tb bs x y = do
  x ← tr-term tb bs x
  y ← tr-term tb bs y
  return (call "=" (x ∷ y ∷ []))

-- A binder of a formula is either a variable of some sort or a premise
data Kind : Set where
  sorted premise : Kind

record Formula : Set where
  field
    binders : List (String × Kind)   -- in order
    vars : List Binder
    premises : List Binder
    conclusion : Exp

-- Walk ∀ xs → premises → x ≡ y.  Variables get names from `vname`,
-- premises from `pname`.
tr-formula : Table → (vname pname : ℕ → String) → Type → TC Formula
tr-formula tb vname pname ty = go [] [] [] [] ty
  where
    go : List String → List (String × Kind) → List Binder → List Binder → Type → TC Formula
    go bs ks vs ps (≡-type _ x y) = do
      e ← tr-eq tb bs x y
      return (record { binders = L.reverse ks ; vars = L.reverse vs
                     ; premises = L.reverse ps ; conclusion = e })
    go bs ks vs ps (pi (arg _ (≡-type _ x y)) (abs _ b)) = do
      e ← tr-eq tb bs x y
      let n = pname (L.length ps)
      go (n ∷ bs) ((n , premise) ∷ ks) vs ((n , e) ∷ ps) b
    go bs ks vs ps (pi (arg _ a) (abs _ b)) = do
      s ← closed (L.length bs) a >>= sym-of tb
      let n = vname (L.length vs)
      go (n ∷ bs) ((n , sorted) ∷ ks) ((n , const s) ∷ vs) ps b
    go _ _ _ _ t = typeError (strErr "expected ∀ xs → premises → x ≡ y, found " ∷ termErr t ∷ [])

-- Premises p₁ … pₙ and the conclusion e give (or (not p₁) … (or (not pₙ) e))
imply : List Exp → Exp → Exp
imply ps e = L.foldr (λ p e → call "or" (call "not" (p ∷ []) ∷ e ∷ [])) e ps

-- a symbol of signature (as , r)
dec-symbol : Table → (Term × String) × (List Term × Term) → TC Smt
dec-symbol tb ((k , s) , as , r) = do
  as ← mapM (λ a → const <$> sym-of tb a) as
  r ← sym-of tb r
  return (case as of λ where
    [] → dec-const s (const r)
    as → dec-fun s as (const r))

dec-hint : Table → String × Type → TC Smt
dec-hint tb (n , ty) = do
  f ← tr-formula tb (λ i → "zb" S.++ show i) (λ i → "zp" S.++ show i) ty
  return (assert n (Formula.vars f) (imply (L.map proj₂ (Formula.premises f)) (Formula.conclusion f)))


------------------------------------------------------------------------
-- The problem

-- A proof of the problem is a closed term over its binders: the
-- sorts, functions and hints, then the variables and premises of the
-- goal.  `keys` are the first three with their terms, `goal` are the
-- binders of the goal.
record Problem : Set where
  field
    smt : List Smt
    keys : Table
    goal : List (String × Kind)

-- The symbols of a goal and hints: the types of the hints, and the
-- sorts and the functions named, with the signatures of the functions
record Symbols : Set where
  field
    hint-types : List Type
    sorts functions : Table
    signatures : List (List Term × Term)

symbols : Type → List Term → TC Symbols
symbols goal hs = do
  htys ← mapM (λ h → inferType h >>= normalise) hs
  ss₀ , fs ← foldrM (collect-formula 0) ([] , []) (goal ∷ htys)
  -- the sorts of the functions too
  sigs ← mapM signature fs
  let ss = L.foldl (λ ss (as , r) → L.foldl (λ ss a → add a ss) (add r ss) as) ss₀ sigs
  return (record { hint-types = htys ; sorts = name-all "zs" 0 ss
                 ; functions = name-all "zf" 0 fs ; signatures = sigs })

-- the keys of a problem: the sorts, the functions and the hints
keys-of : Symbols → List Term → Table
keys-of sy hs = Symbols.sorts sy L.++ Symbols.functions sy L.++ name-all "za" 0 hs

problem : Type → List Term → TC Problem
problem goal hs = do
  sy ← symbols goal hs
  let open Symbols sy
  let tb = sorts L.++ functions
  decs ← mapM (dec-symbol tb) (L.zip functions signatures)
  axs ← mapM (dec-hint tb) (L.zip (L.map proj₂ (name-all "za" 0 hs)) hint-types)
  g ← tr-formula tb (λ i → "zk" S.++ show i) (λ i → "zh" S.++ show i) goal
  let smt = L.map (λ (_ , s) → dec-sort s 0) sorts L.++ decs L.++ axs
            L.++ [ assert-not "zg0" (Formula.vars g) (Formula.premises g) (Formula.conclusion g) ]
  return (record { smt = smt ; keys = keys-of sy hs ; goal = Formula.binders g })

-- the binders of a goal  ∀ xs → premises → x ≡ y,  named as by tr-formula
goal-binders : Type → List (String × Kind)
goal-binders = go 0 0
  where
    go : ℕ → ℕ → Type → List (String × Kind)
    go v p (pi (arg _ (≡-type _ _ _)) (abs _ b)) = ("zh" S.++ show p , premise) ∷ go v (suc p) b
    go v p (pi _ (abs _ b)) = ("zk" S.++ show v , sorted) ∷ go (suc v) p b
    go _ _ _ = []

-- The type of the proofs of a problem, over its opaque names:
--
--   (zs0 : Set) → (zf0 : zs0 → zs0 → zs0) → … → (za0 : ∀ (zb0 : zs0) → …) → …
--     → (zk0 : zs0) → … → (zh0 : …) → … → conclusion
--
-- Printing is safe here: the names are ours, not Agda's.

agda-exps : List Exp → List String

agda-exp : Exp → String
agda-exp (var x) = x
agda-exp (const x) = x
agda-exp (call "=" (a ∷ b ∷ [])) = agda-exp a S.++ " ≡ " S.++ agda-exp b
agda-exp (call "or" (call "not" (p ∷ []) ∷ q ∷ [])) = "(" S.++ agda-exp p S.++ " → " S.++ agda-exp q S.++ ")"
agda-exp (call f []) = f
agda-exp (call f es) = "(" S.++ S.unwords (f ∷ agda-exps es) S.++ ")"

agda-exps [] = []
agda-exps (e ∷ es) = agda-exp e ∷ agda-exps es

agda-forall : List Binder → Exp → String
agda-forall [] e = agda-exp e
agda-forall vs e = "∀ " S.++ S.unwords (L.map (λ (x , t) → "(" S.++ x S.++ " : " S.++ agda-exp t S.++ ")") vs)
                   S.++ " → " S.++ agda-exp e

-- the binders of the proofs and their types, and the conclusion
proof-binders : List Smt → List (String × String) × String
proof-binders [] = [] , "⊥"    -- no goal; `problem` always has one
proof-binders (s ∷ ss) with proof-binders ss
... | bs , c = case s of λ where
  (dec-sort x _) → (x , "Set") ∷ bs , c
  (dec-const x t) → (x , agda-exp t) ∷ bs , c
  (dec-fun x as r) → (x , S.intersperse " → " (agda-exps (as L.++ [ r ]))) ∷ bs , c
  (assert x vs e) → (x , agda-forall vs e) ∷ bs , c
  (assert-not _ vs ps e) → L.map (λ (x , t) → x , agda-exp t) (vs L.++ ps) L.++ bs , agda-exp e
  (dec-type x _) → bs , c

proof-type : Problem → String
proof-type p = let bs , c = proof-binders (Problem.smt p) in
  S.concat (L.map (λ (x , t) → "(" S.++ x S.++ " : " S.++ t S.++ ") → ") bs) S.++ c

-- the variables of kind k among the binders bs of the goal, under bs
locals : Kind → List (String × Kind) → List Term
locals k bs = go (L.length bs) bs
  where
    go : ℕ → List (String × Kind) → List Term
    go (suc n) ((_ , k′) ∷ bs) = (case (k , k′) of λ where
      (sorted , sorted) → [ var n [] ]
      (premise , premise) → [ var n [] ]
      _ → []) L.++ go n bs
    go _ _ = []

-- the problem for a hole
hole-problem : Hints → Term → TC Problem
hole-problem hints hole = do
  goal ← inferType hole >>= normalise
  hs ← split-hints <$> quoteTC hints
  problem goal hs

-- t applied to more arguments
apply-to : Term → List Term → TC Term
apply-to (def f as) ts = return (def f (as L.++ L.map vArg ts))
apply-to (var i as) ts = return (var i (as L.++ L.map vArg ts))
apply-to t _ = typeError (strErr "expected a name or a variable, found " ∷ termErr t ∷ [])

-- Fill a hole with a proof pf of the problem, applied to the terms of
-- the symbols and hints, and to the goal's binders
fill-with : Table → List (String × Kind) → Term → Term → TC ⊤
fill-with keys bs pf hole = do
  let n = L.length bs
  t ← apply-to (weaken n pf) (L.map (weaken n ∘ proj₁) keys
                              L.++ locals sorted bs L.++ locals premise bs)
  unify hole (L.foldr (λ (x , _) t → lam visible (abs x t)) t bs)

fill : Problem → Term → Term → TC ⊤
fill p = fill-with (Problem.keys p) (Problem.goal p)

macro
  -- The problem as text:  smt-problem (∀ x → x + ze ≡ x) (neutl ∷ [])
  smt-problem : Term → Hints → Term → TC ⊤
  smt-problem goal hints hole = do
    goal ← normalise goal
    hs ← split-hints <$> quoteTC hints
    p ← problem goal hs
    unify hole (lit (string (print-prog (Problem.smt p))))

  -- In a hole: fail with the problem and, as comments, the terms its
  -- symbols stand for and how to prove it by hand: Vampire and isinglass
  -- give the body of a definition
  --
  --   proof : (zs0 : Set) → … → conclusion
  --   proof zs0 … =
  --     <the output of  ising vampire agda_term>
  --
  -- to be used with  apply-proof proof hints.
  vampire-problem : Hints → Term → TC ⊤
  vampire-problem hints hole = do
    p ← hole-problem hints hole
    let bs , _ = proof-binders (Problem.smt p)
    typeError (strErr (print-prog (Problem.smt p))
               ∷ L.concatMap (λ (k , s) → strErr ("\n; " S.++ s S.++ " = ") ∷ termErr k ∷ [])
                             (Problem.keys p)
               L.++ L.map strErr
                 ( "\n;"
                 ∷ "\n; To prove the goal by hand:"
                 ∷ "\n; 1. Save the lines above that start with (declare or (assert as problem.smt2."
                 ∷ "\n; 2. Prove it with Vampire and translate the proof to Agda with isinglass:"
                 ∷ "\n;      vampire --input_syntax smtlib2 -p tptp problem.smt2 | ising --optimise vampire agda_term"
                 ∷ "\n; 3. Above this definition, add one of any name with the output of 2 indented as its body:"
                 ∷ ("\n;      proof : " S.++ proof-type p)
                 ∷ ("\n;      proof " S.++ S.unwords (L.map proj₁ bs) S.++ " =")
                 ∷ "\n;        <the output of 2>"
                 ∷ "\n;    _≡_, sym, trans, cong and letp (from Problem) must be in scope there."
                 ∷ "\n; 4. Replace vampire-problem by apply-proof, with the same hints:"
                 ∷ "\n;      apply-proof proof hints" ∷ []))

  -- In a hole: apply a proof p of the problem to the terms of its
  -- symbols, the hints and the goal's binders.  p is usually pasted by
  -- hand, or imported.
  apply-proof : Term → Hints → Term → TC ⊤
  -- Only the keys and the goal's binders are needed, not the SMT text.
  apply-proof pf hints hole = do
    goal ← inferType hole >>= normalise
    hs ← split-hints <$> quoteTC hints
    sy ← symbols goal hs
    fill-with (keys-of sy hs) (goal-binders goal) pf hole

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

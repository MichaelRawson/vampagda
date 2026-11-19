open import Reflection hiding (_>>=_;  pure; _>>_)
open import Reflection.AST.Term as T
open import Reflection.AST.Argument
open import Reflection.TCM.Instances
import Agda.Builtin.Reflection

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Data.List as L
open import Data.String hiding (_++_)
open import Data.Product hiding (_<*>_)
open import Data.Nat
open import Data.Unit
open import Data.Empty
open import Data.Bool as 𝔹
open import Text.Printf
open import Function

open import Effect.Monad
open RawMonad {{...}}

open import Smt


-- FIXME: this is incredibly simplified for now.
fun-args-ret : Type → List Binder → TC (List Binder × Ty)
fun-args-ret (def t []) l = return (l , Smt.const (showName t))
fun-args-ret (Π[ n ∶ arg i (def t args) ] x) l =
  -- NOTE: these names `n` might be underscores most of the time
  fun-args-ret x ((n , Smt.const (showName t)) ∷ l)
fun-args-ret _ _ =
  typeError (strErr "we assume that constructor arguments must be type definitions" ∷ [])


extract-cons-args : Name → TC Smt.Arg
extract-cons-args n = do
  t ← getType n
  as , _ ← fun-args-ret t []
  return (showName n , L.reverse as)

extract-cons : List Name → TC (List Smt.Arg)
extract-cons [] = return []
extract-cons (c ∷ cs) = _∷_ <$> extract-cons-args c <*> extract-cons cs


extract-data : (name : String) → Definition → TC Smt
extract-data n (data-type pars cs) = dec-type n <$> extract-cons cs
extract-data n _ = typeError (strErr "right now we can only extract `data` definitions" ∷ [])

-- NOTE: We turn functions of no arguments into constants
extract-fun-ty : (name : String) → Type → TC Smt
extract-fun-ty n t = do
  as , r ← fun-args-ret t []
  case as of λ where
    [] → return (dec-const n r)
    as → return (dec-fun n (L.reverse $ L.map proj₂ as) r)


tel-binders : Telescope → List Binder → TC (List Binder)
tel-binders [] l = return l
tel-binders ((n , arg _ (def t _)) ∷ ts) l = tel-binders ts ((n , Smt.const (showName t)) ∷ l)
tel-binders _ _ = typeError (strErr "unexpected type in telescope" ∷ [])

binders-lookup : List Binder → ℕ → TC String
binders-lookup (x ∷ l) zero = return (proj₁ x)
binders-lookup (x ∷ l) (suc n) = binders-lookup l n
binders-lookup _ _ = typeError (strErr "wrong de Bruijn index" ∷ [])


extract-args : (bs : List Binder) → List (Reflection.Arg Term) → TC (List Exp)

extract-term : (bs : List Binder) → Term → TC Exp
-- For now variables are first-order, so we cannot call them
extract-term bs (var x []) = Smt.var <$> binders-lookup bs x
extract-term bs (lit (nat n)) = convert-nat n
  where
    -- TODO: Figure out what happens if zero/suc do not come
    --       from built-in Nat, is this going to work?
    convert-nat : ℕ → _
    convert-nat 0       = return $ Smt.call (showName (quote zero)) []
    convert-nat (suc n) = Smt.call (showName (quote suc)) ∘ L.[_] <$> convert-nat n
extract-term bs (con c args) = Smt.call (showName c) <$> extract-args bs args
extract-term bs (def f args) = Smt.call (showName f) <$> extract-args bs args
extract-term _ t = typeError (strErr "invalid construction in the term " ∷ termErr t ∷ [])

extract-args bs [] = return []
extract-args bs (arg _ t ∷ ts) = _∷_ <$> extract-term bs t <*> extract-args bs ts


extract-patterns : (bs : List Binder) → List (Reflection.Arg Pattern) → TC (List Exp)

extract-pattern : (bs : List Binder) → Pattern → TC Exp
extract-pattern bs (con c ps) = Smt.call (showName c) <$> extract-patterns bs ps
extract-pattern bs (dot t) = extract-term bs t
extract-pattern bs (var x) = Smt.var <$> binders-lookup bs x
extract-pattern _ p = typeError (strErr "unexpected pattern " ∷ ErrorPart.pattErr p ∷ [])

extract-patterns bs [] = return []
extract-patterns bs (arg _ p ∷ ps) = _∷_ <$> extract-pattern bs p <*> extract-patterns bs ps


extract-clause : (c : ℕ) (n : String) → (bs : List Binder) → List (Reflection.Arg Pattern) → Term → TC Smt
extract-clause c n bs ps t = do
  pats ← extract-patterns bs ps
  b ← extract-term bs t
  return (assert (printf "%s-clause-%u" n c) (L.reverse bs) (call "=" ((call n pats) ∷ b ∷ [])))

extract-clauses : (c : ℕ) (n : String) → (cs : Clauses) → TC (List Smt)
extract-clauses c n [] = return []
extract-clauses c n (clause tel ps t ∷ cs) = do
  bs ← tel-binders tel []
  t ← inContext (reverse tel) (normalise t)
  smt ← extract-clause c n bs ps t
  smts ← extract-clauses (1 + c) n cs
  return (smt ∷ smts)
extract-clauses c n (absurd-clause tel ps ∷ cs) = extract-clauses c n cs


pattern noteq eqname eqlvl eqty x y t =  vΠ[ eqname ∶   def (quote _≡_) (eqlvl ⟅∷⟆ eqty ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ []) ]
  t

-- Translate (= x y) in the context of binders
extract-eq : List (Binder × Bool) → Term → Term → TC Exp
extract-eq bs x y = do
  let bs′ = L.map proj₁ bs
  x ← extract-term bs′ x
  y ← extract-term bs′ y
  return (call "=" (x ∷ y ∷ []))

is-⊥ : Term → TC Bool
is-⊥ t = do
  bot ← quoteTC ⊥ >>= normalise
  return (does (t T.≟ bot))

-- Binders are marked with "true" for variable that becomes part
-- of forall, and it is marked with "false" when it is translated
-- into premises within the implication, e.g.
--
--    (x : Nat) (x0 : x ≡ 0) (y : Nat) (xy : x ≡ y) → x ≡ x + y
--
--  returns
--
--   ((x, true) (x0 , false) (y, true) (xy : false))  , (= x (+ x y))
--
thm-args-ret : Type → List (Binder × Bool)
              → TC (List (Binder × Bool) × Exp)
-- Last argument, must be equality for now
thm-args-ret (def (quote _≡_) (_ ⟅∷⟆ _ ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ [])) bs = do
  e ← extract-eq bs x y
  return (bs , e)

thm-args-ret (Π[ n ∶ arg i (def t []) ] r) bs
  = thm-args-ret r (((n , Smt.const (showName t)) , true) ∷ bs)

thm-args-ret (Π[ n ∶ arg i (def (quote _≡_) (_ ⟅∷⟆ _ ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ []))] r) bs = do
  e ← extract-eq bs x y
  -- If r ≡ ⊥, we are at the last argument of the function (x ≢ y),
  -- otherwise we assume that this is just a premise
  true ← is-⊥ r
    where false → thm-args-ret r (((n , e) , false) ∷ bs)
  return (bs , call "not" (e ∷ []))

-- (x ≢ y) → r
thm-args-ret (Π[ n ∶ arg i (noteq _ _ _ x y t)] r) bs = do
  true ← is-⊥ t
    where false → typeError (strErr "expected ⊥, found " ∷ termErr t ∷ [])
  e ← extract-eq bs x y
  thm-args-ret r (((n , call "not" (e ∷ [])) , false) ∷ bs)

thm-args-ret _ _ =
  typeError (strErr "we assume that arguments are simple types or equalities"  ∷ [])

-- Split the (reversed) result of thm-args-ret into variables
-- and premises, both in the original order.
split-binders : List (Binder × Bool) → List Binder × List Binder
split-binders bs = select true , select false
  where
    select : Bool → List Binder
    select b = L.reverse $ L.map proj₁ $ filter (λ (_ , b′) → b′ 𝔹.≟ b) bs

-- Premises p₁ … pₙ and the goal e give (or (not p₁) … (or (not pₙ) e))
imply : List Exp → Exp → Exp
imply ps e = L.foldr (λ p e → call "or" (call "not" (p ∷ []) ∷ e ∷ [])) e ps

extract-goal : (n : String) (ty : Type) → TC Smt
extract-goal n ty = do
  bs , r ← thm-args-ret ty []
  let vars , imps = split-binders bs
  return (assert-not n vars imps r)

extract-thm : (n : String) (ty : Type) → TC Smt
extract-thm n ty = do
  bs , r ← thm-args-ret ty []
  let vars , imps = split-binders bs
  return (assert n vars (imply (L.map proj₂ imps) r))


macro
  -- Type name as sort
  kty : Name → Term → TC ⊤
  kty n a = return (dec-sort (showName n) 0) >>= quoteTC >>= unify a

  kdata : Name → Term → TC ⊤
  kdata n a = getDefinition n >>= extract-data (showName n) >>= quoteTC >>= unify a

  kfun-ty : Name → Term → TC ⊤
  kfun-ty n a = getType n >>= normalise >>= extract-fun-ty (showName n) >>= quoteTC >>= unify a

  kfun-cl : Name → Term → TC ⊤
  kfun-cl n a = do
    (function cs) ← getDefinition n where _ → typeError (strErr "def expected" ∷ [])
    l ← extract-clauses 1 (showName n) cs
    quoteTC l >>= unify a

  kgoal : Name → Term → TC ⊤
  kgoal n a = getType n >>= normalise >>= extract-goal (showName n) >>= quoteTC >>= unify a

  kthm : Name → Term → TC ⊤
  kthm n a = getType n >>= normalise >>= extract-thm (showName n) >>= quoteTC >>= unify a

  getty : Name → Term → TC ⊤
  getty n a = getType n >>= normalise >>= quoteTC >>= unify a

  getdef : Name → Term → TC ⊤
  getdef n a = getDefinition n >>= quoteTC >>= unify a

  getname : Name → Term → TC ⊤
  getname n a = return (Agda.Builtin.Reflection.primShowQName n) >>= quoteTC >>= unify a


  kfun : Name → Term → TC ⊤
  kfun n a = do
    ty ← getType n >>= extract-fun-ty (showName n)
    (function cs) ← getDefinition n where _ → typeError (strErr "def expected" ∷ [])
    cl ← extract-clauses 1 (showName n) cs
    quoteTC (ty ∷ cl) >>= unify a

module Test where
  data N : Set where
    z : N
    s : N → N

  s-inj : ∀ x y → s x ≡ s y → x ≡ y
  s-inj x y refl = refl


  plus : N → N → N
  plus z b = b
  plus (s a) b = s (plus a b)

  thm : ∀ a b → plus a (s b) ≡ s (plus a b)
  thm z b = refl
  thm (s a) b = cong s (thm a b)

  plus-smts : String
  plus-smts = print-prog (kdata N ∷ kfun plus L.++ [ kgoal thm ])

  postulate
    R : Set
    +-assoc : (x y z : R) → x ≡ x

  -- This ensures that the context is in the right order
  _ : print-prog ([ kthm +-assoc ])
      ≡ "(assert (! (forall ((x Extract.Test.R) (y Extract.Test.R) (z Extract.Test.R)) (= x x)) :named Extract.Test.+-assoc))"
  _ = refl


  _ : print-prog ([ kgoal +-assoc ])
      ≡ "(declare-const x Extract.Test.R)\n(declare-const y Extract.Test.R)\n(declare-const z Extract.Test.R)\n\n(assert-not (! (= x x) :named Extract.Test.+-assoc))"
  _ = refl

module HornTest where

  infixl 6 -_
  infixl 6 _⊕_
  postulate
    R : Set
    𝟘 : R
    -_ : R → R
    _⊕_ : R → R → R
    +-idl : (x : R) → 𝟘 ⊕ x ≡ x
    +-comm : (x y : R) → x ⊕ y ≡ y ⊕ x
    +-assoc : (x y z : R) → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
    +-invl : (x : R) → (- x) ⊕ x ≡ 𝟘

    inv-unique : ∀ x y → x ⊕ y ≡ 𝟘 → x ≡ - y
    𝟘-unique : ∀ x y → x ⊕ y ≡ x → y ≡ 𝟘

  horn₁-stmts = print-prog (kfun-ty 𝟘 ∷ kfun-ty (-_) ∷ [ kfun-ty _⊕_ ]
                            L.++ [ kthm +-idl ]
                            L.++ [ kthm +-comm ]
                            L.++ [ kthm +-assoc ]
                            L.++ [ kthm +-invl ]
                            L.++ [ kthm inv-unique ]
                            L.++ [ kgoal 𝟘-unique ] )

open import Agda.Builtin.Reflection using (withReconstructed; withReduceDefs)
open import Reflection hiding (_>>=_;  pure; _>>_)
open import Reflection.AST.Term
open import Reflection.AST.Argument
open import Reflection.AST.DeBruijn
open import Reflection.TCM.Effectful
open import Reflection.TCM.Instances

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Data.List as L
open import Data.String
open import Data.Product hiding (_<*>_)
open import Data.Maybe hiding (_>>=_)
open import Data.Maybe.Instances
open import Data.Nat
open import Data.Unit
open import Data.Bool
open import Text.Printf
open import Function
open import refhelper

open import Effect.Monad
open import Effect.Monad.State as MS
open import Effect.Functor

open RawMonad {{...}}
open RawMonadState {{...}}

instance
  _ = MS.monad
  _ = monadState 

open import Smt


private variable
  X Y Z : Set

-- FIXME: we could get this through some instance magick from the stdlib
mapM : ∀ {F : Set → Set} → ⦃ RawMonad F ⦄ → (X → F Y) → List X → F (List Y)
mapM f [] = return []
mapM f (x ∷ xs) = do
  fx ← f x
  fxs ← mapM f xs
  return (fx ∷ fxs)


-- FIXME: this is incredibly simplified for now.
fun-args-ret : Type → List Binder → TC (List Binder × Ty)
fun-args-ret (def t []) l = return (l , showName t)
fun-args-ret (Π[ n ∶ arg i (def t args) ] x) l =
  -- NOTE: these names `n` might be underscores most of the time
  fun-args-ret x ((n , showName t) ∷ l)
fun-args-ret _ _ = 
  typeError (strErr "we assume that constructor arguments must be type definitions" ∷ [])


extract-cons-args : Name → TC (Smt.Arg)
extract-cons-args n = do
  t ← getType n
  as , _ ← fun-args-ret t []
  return (showName n , L.reverse as)


extract-data : (name : String) → Definition → TC Smt
extract-data n (data-type pars cs) = do
  as ← mapM extract-cons-args cs
  return (dec-type n as)
extract-data n _ = typeError (strErr "right now we can only extract `data` definitions" ∷ [])

extract-fun-ty : (name : String) → Type → TC Smt
extract-fun-ty n t = do
  as , r ← fun-args-ret t []
  return (dec-fun n (L.reverse $ L.map proj₂ as) r)


tel-binders : Telescope → List Binder → TC (List Binder)
tel-binders [] l = return l
tel-binders ((n , arg (arg-info v m) (def t _)) ∷ ts) l = tel-binders ts ((n , showName t) ∷ l)
tel-binders _ _ = typeError (strErr "unexpected type in telescope" ∷ [])

binders-lookup : List Binder → ℕ → TC String
binders-lookup (x ∷ l) zero = return (proj₁ x)
binders-lookup (x ∷ l) (suc n) = binders-lookup l n
binders-lookup _ _ = typeError (strErr "wrong de Bruijn index" ∷ [])


{-# TERMINATING #-} -- I am lazy to inline mapM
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
extract-term bs (con c args) = Smt.call (showName c)
                                          <$> mapM (extract-term bs ∘ unArg) args
extract-term bs (def f args) = Smt.call (showName f)
                                          <$> mapM (extract-term bs ∘ unArg) args
extract-term _ t = typeError (strErr "invalid construction in the term " ∷ termErr t ∷ [])


{-# TERMINATING #-} -- I am lazy to inline mapM
extract-pattern : (bs : List Binder) → Pattern → TC Exp
extract-pattern bs (con c ps) = Smt.call (showName c)
                                          <$> mapM (extract-pattern bs ∘ unArg) ps
extract-pattern bs (dot t) = extract-term bs t
extract-pattern bs (var x) = Smt.var <$> binders-lookup bs x
extract-pattern _ p = typeError (strErr "unexpected pattern " ∷ ErrorPart.pattErr p ∷ [])

extract-clause : (c : ℕ) (n : String) → (bs : List Binder) → List Pattern → Term → TC Smt
extract-clause c n bs ps t = do
  pats ← mapM (extract-pattern bs) ps
  b ← extract-term bs t
  return (assert (printf "%s-clause-%u" n c) (L.reverse bs) (call "=" ((call n pats) ∷ b ∷ [])))

extract-clauses : (c : ℕ) (n : String) → (cs : Clauses) → TC (List Smt)
extract-clauses c n [] = return []
extract-clauses c n (clause tel ps t ∷ cs) = do
  bs ← tel-binders tel []
  smt ← extract-clause c n bs (L.map unArg ps) t
  smts ← extract-clauses (1 + c) n cs
  return (smt ∷ smts)
extract-clauses c n (absurd-clause tel ps ∷ cs) = extract-clauses c n cs


-- NOTE: this is incredibly simplified right now
-- FIXME: we can join this function with fun-args-ret
thm-args-ret : Type → List Binder → TC (List Binder × Exp)
thm-args-ret (def (quote _≡_) (_ ⟅∷⟆ _ ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ [])) l = do
  x ← extract-term l x
  y ← extract-term l y
  return (l , call "=" (x ∷ y ∷ []))
thm-args-ret (Π[ n ∶ arg i (def t []) ] x) l 
  = thm-args-ret x ((n , showName t) ∷ l)
thm-args-ret _ _ = 
  typeError (strErr "we assume that arguments are simple types" ∷ [])


extract-goal : (n : String) (ty : Type) → TC Smt
extract-goal n ty = do
  -- Reversed context!
  as , r ← thm-args-ret ty []
  return (assert-not n (L.reverse as) r)

extract-thm : (n : String) (ty : Type) → TC Smt
extract-thm n ty = do
  -- Reversed context!
  as , r ← thm-args-ret ty []
  return (assert n (L.reverse as) r)



macro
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
      ≡ "(declare-const x Extract.Test.R)\n(declare-const y Extract.Test.R)\n(declare-const z Extract.Test.R)\n(assert-not (! (= x x) :named Extract.Test.+-assoc))"
  _ = refl

  

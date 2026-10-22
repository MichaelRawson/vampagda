open import Agda.Builtin.Reflection using (withReconstructed; withReduceDefs)
open import Reflection hiding (_>>=_;  pure; _>>_)
open import Reflection.AST.Term as T
open import Reflection.AST.Argument
open import Reflection.AST.DeBruijn
open import Reflection.TCM.Effectful
open import Reflection.TCM.Instances

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Data.List as L
open import Data.String hiding (_++_)
open import Data.Product hiding (_<*>_)
open import Data.Maybe hiding (_>>=_)
open import Data.Maybe.Instances
open import Data.Nat
open import Data.Unit
open import Data.Empty
open import Data.Bool as 𝔹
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
fun-args-ret (def t []) l = return (l , Smt.const (showName t))
fun-args-ret (Π[ n ∶ arg i (def t args) ] x) l =
  -- NOTE: these names `n` might be underscores most of the time
  fun-args-ret x ((n , Smt.const (showName t)) ∷ l)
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

-- NOTE: We turn functions of no arguments into constants
extract-fun-ty : (name : String) → Type → TC Smt
extract-fun-ty n t = do
  as , r ← fun-args-ret t []
  case as of λ where
    [] → return (dec-const n r)
    as → return (dec-fun n (L.reverse $ L.map proj₂ as) r)


tel-binders : Telescope → List Binder → TC (List Binder)
tel-binders [] l = return l
tel-binders ((n , arg (arg-info v m) (def t _)) ∷ ts) l = tel-binders ts ((n , Smt.const (showName t)) ∷ l)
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
  t ← inContext (reverse tel) (normalise t)
  smt ← extract-clause c n bs (L.map unArg ps) t
  smts ← extract-clauses (1 + c) n cs
  return (smt ∷ smts)
extract-clauses c n (absurd-clause tel ps ∷ cs) = extract-clauses c n cs


pattern noteq eqname eqlvl eqty x y t =  vΠ[ eqname ∶   def (quote _≡_) (eqlvl ⟅∷⟆ eqty ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ []) ]
  t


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
  let bs′ = proj₁ $ unzip bs
  x ← extract-term bs′ x
  y ← extract-term bs′ y
  return (bs , call "=" (x ∷ y ∷ []))

thm-args-ret (Π[ n ∶ arg i (def t []) ] r) bs
  = thm-args-ret r (((n , Smt.const (showName t)) , true) ∷ bs)

thm-args-ret (Π[ n ∶ arg i (def (quote _≡_) (_ ⟅∷⟆ _ ⟅∷⟆ x ⟨∷⟩ y ⟨∷⟩ []))] r) bs = do
  let bs′ = proj₁ $ unzip bs
  x ← extract-term bs′ x
  y ← extract-term bs′ y
  let t = call "=" (x ∷ y ∷ [])
  -- If r ≡ ⊥, we are at the last argument of the function (x ≢ y)
  bot ← quoteTC ⊥ >>= normalise
  yes _ ← pure (r T.≟ bot)
    -- Otehwise we assume that this is just a premise
    where _ → thm-args-ret r (((n , t) , false) ∷ bs) 
  return (bs , call "not" (t ∷ []))

-- (x ≢ y) → r
thm-args-ret (Π[ n ∶ arg i (noteq _ _ _ x y t)] r) bs = do
  bot ← quoteTC ⊥ >>= normalise
  yes _ ← pure (t T.≟ bot)
    where _ → typeError (strErr "expected ⊥, found " ∷ termErr t ∷ [])
  let bs′ = proj₁ $ unzip bs
  x ← extract-term bs′ x
  y ← extract-term bs′ y
  let t = call "not" (call "=" (x ∷ y ∷ []) ∷ [])
  thm-args-ret r (((n , t) , false) ∷ bs) 


thm-args-ret _ _ = 
  typeError (strErr "we assume that arguments are simple types or equalities"  ∷ [])

-- Arguments: reversed list of premises and the goal.
-- Returns implication from premises to the goal.
imply : List Exp → Exp → Exp
imply [] e = e
imply (x ∷ xs) e = imply xs (call "=>" (x ∷ e ∷ []))


imply~or : List Exp → Exp → Exp
imply~or [] e = e
imply~or (x ∷ xs) e = imply~or xs (call "or" (call "not" (x ∷ []) ∷ e ∷ [])) 


--here we could convert between p=>q and ~p|q
--imply (x ∷ xs) e = imply xs (call "or" ((call "not" (x ∷ [])) ∷ e ∷ []))

extract-goal : (n : String) (ty : Type) → TC Smt
extract-goal n ty = do
  -- Reversed context!
  --as , r ← thm-args-ret ty []
  bs , r ← thm-args-ret ty []
  let vars = proj₁ $ unzip $ filter (λ (_ , b) → b 𝔹.≟ true) bs
  let imps = proj₁ $ unzip $ filter (λ (_ , b) → b 𝔹.≟ false) bs
  return (assert-not n (L.reverse vars) (L.reverse imps) r)

extract-thm : (n : String) (ty : Type) → TC Smt
extract-thm n ty = do
  -- Reversed context!
  --as , r ← thm-args-ret ty []
  bs , r ← thm-args-ret ty []
  let vars = proj₁ $ unzip $ filter (λ (_ , b) → b 𝔹.≟ true) bs
  let imps = L.map proj₂ $ proj₁ $ unzip $ filter (λ (_ , b) → b 𝔹.≟ false) bs
  return (assert n (L.reverse vars) (imply~or imps r))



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

  infixl 10 _⊡_
  _⊡_ = trans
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
    
  
{-
  record MaybeSym (A B : Set) : Set where
    field
      maybe_sym : A → B
  open MaybeSym {{...}} public

  instance
    YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
    YesSym = record {maybe_sym = sym}

    NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
    NoSym = record {maybe_sym = λ x → x}

  rw : ∀ {X Y : Set} (F G : X → Y) {l r : X} → F l ≡ G l → l ≡ r → F r ≡ G r
  rw F G p q = trans (cong F (sym q)) (trans p (cong G q))
  
  inv-unique : ∀ x y → x ⊕ y ≡ 𝟘 → x ≡ - y
  inv-unique x y p = maybe_sym f7 where
    f1 : ∀ x0 → (_⊕_ (𝟘) x0) ≡ x0
    f1 x0 = maybe_sym (+-idl x0)
    f2 : ∀ x0 x1 → (_⊕_ x1 x0) ≡ (_⊕_ x0 x1)
    f2 x0 x1 = maybe_sym (+-comm x0 x1)
    f3 : ∀ x0 x1 x2 → (_⊕_ x0 (_⊕_ x1 x2)) ≡ (_⊕_ (_⊕_ x0 x1) x2)
    f3 x0 x1 x2 = maybe_sym (+-assoc x0 x1 x2)
    f4 : ∀ x0 → (𝟘) ≡ (_⊕_ (-_ x0) x0)
    f4 x0 = maybe_sym (+-invl x0)
    f5 : (𝟘) ≡ (_⊕_ (x) (y))
    f5 = maybe_sym (p)
    f9 : ∀ x0 → (_⊕_ (𝟘) x0) ≡ x0
    f9 x0 = (f1 x0)
    f10 : ∀ x0 x1 → (_⊕_ x1 x0) ≡ (_⊕_ x0 x1)
    f10 x0 x1 = (f2 x0 x1)
    f11 : ∀ x0 x1 x2 → (_⊕_ x1 (_⊕_ x2 x0)) ≡ (_⊕_ (_⊕_ x1 x2) x0)
    f11 x0 x1 x2 = (f3 x1 x2 x0)
    f12 : ∀ x0 → (𝟘) ≡ (_⊕_ (-_ x0) x0)
    f12 x0 = (f4 x0)
    f13 : (𝟘) ≡ (_⊕_ (x) (y))
    f13 = (f5)
    f21 : ∀ x0 → (_⊕_ x0 (𝟘)) ≡ x0
    f21 x0 = rw (λ ❌ → (❌)) (λ ❌ → x0) (f9 x0) (f10 x0 (𝟘)) 
    f22 : ∀ x0 → (𝟘) ≡ (_⊕_ x0 (-_ x0))
    f22 x0 = rw (λ ❌ → (𝟘)) (λ ❌ → (❌)) (f12 x0) (f10 x0 (-_ x0))
    f28 : ∀ x0 → (_⊕_ (𝟘) x0) ≡ (_⊕_ (x) (_⊕_ (y) x0))
    f28 x0 = rw (λ ❌ → (_⊕_ (❌) x0)) (λ ❌ → (_⊕_ (x) (_⊕_ (y) x0))) (sym (f11 x0 (x) (y))) (sym (f13))
    f33 : ∀ x0 → (_⊕_ (x) (_⊕_ (y) x0)) ≡ x0
    f33 x0 = rw (λ ❌ → (_⊕_ (x) (_⊕_ (y) x0))) (λ ❌ → (❌)) (sym (f28 x0)) (f9 x0)
    f57 : (-_ (y)) ≡ (_⊕_ (x) (𝟘))
    f57 = rw (λ ❌ → (-_ (y))) (λ ❌ → (_⊕_ (x) (❌))) (sym (f33 (-_ (y)))) (sym (f22 (y)))
    f60 : (x) ≡ (-_ (y))
    f60 = rw (λ ❌ → (❌)) (λ ❌ → (-_ (y))) (sym (f57)) (f21 (x))
    f14 : (x) ≡ (-_ (y))
    f14 = (f60)
    f8 : (x) ≡ (-_ (y))
    f8 = (f14)
    f7 : (x) ≡ (-_ (y))
    f7 = (f8)

  𝟘-unique : ∀ x y → x ⊕ y ≡ x → y ≡ 𝟘
  𝟘-unique x y z = maybe_sym f8 where
      f1 : ∀ x0 → (_⊕_ (𝟘) x0) ≡ x0
      f1 x0 = maybe_sym (+-idl x0)
      f3 : ∀ x0 x1 x2 → (_⊕_ x0 (_⊕_ x1 x2)) ≡ (_⊕_ (_⊕_ x0 x1) x2)
      f3 x0 x1 x2 = maybe_sym (+-assoc x0 x1 x2)
      f4 : ∀ x0 → (𝟘) ≡ (_⊕_ (-_ x0) x0)
      f4 x0 = maybe_sym (+-invl x0)
      f6 : (x) ≡ (_⊕_ (x) (y))
      f6 = maybe_sym (z)
      f11 : ∀ x0 → (_⊕_ (𝟘) x0) ≡ x0
      f11 x0 = (f1 x0)
      f13 : ∀ x0 x1 x2 → (_⊕_ x1 (_⊕_ x2 x0)) ≡ (_⊕_ (_⊕_ x1 x2) x0)
      f13 x0 x1 x2 = (f3 x1 x2 x0)
      f14 : ∀ x0 → (𝟘) ≡ (_⊕_ (-_ x0) x0)
      f14 x0 = (f4 x0)
      f16 : (x) ≡ (_⊕_ (x) (y))
      f16 = (f6)
      f42 : ∀ x0 x1 → (_⊕_ (-_ x0) (_⊕_ x0 x1)) ≡ (_⊕_ (𝟘) x1)
      f42 x0 x1 = rw (λ ❌ → (_⊕_ (-_ x0) (_⊕_ x0 x1))) (λ ❌ → (_⊕_ (❌) x1)) (f13 x1 (-_ x0) x0) (sym (f14 x0))
      f51 : ∀ x0 x1 → (_⊕_ (-_ x0) (_⊕_ x0 x1)) ≡ x1
      f51 x0 x1 = rw (λ ❌ → (_⊕_ (-_ x0) (_⊕_ x0 x1))) (λ ❌ → (❌)) (f42 x0 x1) (f11 x1)
      f87 : (y) ≡ (_⊕_ (-_ (x)) (x))
      f87 = rw (λ ❌ → (y)) (λ ❌ → (_⊕_ (-_ (x)) (❌))) (sym (f51 (x) (y))) (sym (f16))
      f91 : (𝟘) ≡ (y)
      f91 = rw (λ ❌ → (❌)) (λ ❌ → (y)) (sym (f87)) (sym (f14 (x)))
      f17 : (𝟘) ≡ (y)
      f17 = (f91)
      f9 : (𝟘) ≡ (y)
      f9 = (f17)
      f8 : (𝟘) ≡ (y)
      f8 = (f9)
-}

  horn₁-stmts = print-prog (kfun-ty 𝟘 ∷ kfun-ty (-_) ∷ [ kfun-ty _⊕_ ]
                            L.++ [ kthm +-idl ] 
                            L.++ [ kthm +-comm ] 
                            L.++ [ kthm +-assoc ] 
                            L.++ [ kthm +-invl ] 
                            L.++ [ kthm inv-unique ] 
                            L.++ [ kgoal 𝟘-unique ] )

--open HornTest

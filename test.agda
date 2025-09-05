{-# OPTIONS --rewriting --confluence-check #-}
open import Relation.Binary.PropositionalEquality

infixl 10 _⊡_
_⊡_ = trans

{-# DISPLAY trans = _⊡_ #-}


-- Experiment
-- We can try to add rewrite rules to help proof normalisation,
-- but it is quite unreliable.
{-# BUILTIN REWRITE _≡_ #-}
sym-sym : {X : Set}{x y : X}{p : x ≡ y} → sym (sym p) ≡ p
sym-sym {p = refl} = refl

sym-trans : {X : Set}{x y z : X}{p : x ≡ y}{q : y ≡ z}
          → sym (trans p q) ≡ trans (sym q) (sym p)
sym-trans {p = refl}{q = refl} = refl


{-# REWRITE sym-sym trans-reflʳ sym-trans sym-cong 
            cong-id trans-assoc  #-}




postulate
  X : Set
  mul : X → X → X
  eps : X

  assoc : ∀ x y z → mul (mul x y) z ≡ mul x (mul y z) 
  idl : ∀ x → mul eps x ≡ x
  sq : ∀ x → mul x x ≡ eps

  comm : ∀ x y → mul x y ≡ mul y x

rw : ∀ {X Y : Set} (F G : X → Y) {l r : X} → F l ≡ G l → l ≡ r → F r ≡ G r
rw F G p q = trans (cong F (sym q)) (trans p (cong G q))

rw-Gconst : ∀ {X Y : Set} (F : X → Y) (G : Y) {l r : X} → F l ≡ G → l ≡ r → F r ≡ G
rw-Gconst F G p q = trans (cong F (sym q)) p

rw-Fconst : ∀ {X Y : Set} (F : Y) (G : X → Y) {l r : X} → F ≡ G l → l ≡ r → F ≡ G r
rw-Fconst F G p q = trans p (cong G q)

rw-FGconst : ∀ {X Y : Set} (F : Y) (G : Y) {l r : X} → F ≡ G → l ≡ r → F ≡ G
rw-FGconst F G p q = p

rw-FconstGid : ∀ {X : Set} (F : X) {-(G : X → Y)-} {l r : X} → F ≡ l → l ≡ r → F ≡ r
rw-FconstGid F p q = trans p q

rw-GconstFid : ∀ {X : Set} {-(F : X → Y)-} (G : X) {l r : X} → l ≡ G → l ≡ r → r ≡ G
rw-GconstFid G p q = trans (sym q) p 


record MaybeSym (A B : Set) : Set where
  field
    maybe_sym : A → B
open MaybeSym {{...}} public

instance
  YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
  YesSym = record {maybe_sym = sym}
  NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
  NoSym = record {maybe_sym = λ x → x}

-- Vampire-generated
test : ∀ x y → mul x y ≡ mul y x
test x y = maybe_sym f5 where
  f1 : ∀ x0 x1 x2 → (mul x0 (mul x1 x2)) ≡ (mul (mul x0 x1) x2)
  f1 x0 x1 x2 = maybe_sym (assoc x0 x1 x2)
  f2 : ∀ x0 → (mul (eps) x0) ≡ x0
  f2 x0 = maybe_sym (idl x0)
  f3 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f3 x0 = maybe_sym (sq x0)
  f7 : ∀ x0 x1 x2 → (mul x1 (mul x2 x0)) ≡ (mul (mul x1 x2) x0)
  f7 x0 x1 x2 = (f1 x1 x2 x0)
  f8 : ∀ x0 → (mul (eps) x0) ≡ x0
  f8 x0 = (f2 x0)
  f9 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f9 x0 = (f3 x0)
  f12 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ (mul (eps) x1)
  f12 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (mul (❌) x1)) (f7 x1 x0 x0) (sym (f9 x0))
  f15 : ∀ x0 x1 → (eps) ≡ (mul x0 (mul x1 (mul x0 x1)))
  f15 x0 x1 = rw (λ ❌ → (eps)) (λ ❌ → (❌)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))
  f17 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ x1
  f17 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (❌)) (f12 x0 x1) (f8 x1)
  f20 : ∀ x0 → (mul x0 (eps)) ≡ x0
  f20 x0 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → x0) (f17 x0 x0) (sym (f9 x0))
  f43 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ (mul x0 (eps))
  f43 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (mul x0 (❌))) (sym (f17 x0 (mul x1 (mul x0 x1)))) (sym (f15 x0 x1))
  f50 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ x0
  f50 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (❌)) (f43 x0 x1) (f20 x0)
  f76 : ∀ x0 x1 → (mul x0 x1) ≡ (mul x1 x0)
  f76 x0 x1 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → (mul x1 x0)) (f17 x0 (mul x1 x0)) (f50 x1 x0)
  f107 : (mul (x) (y)) ≡ (mul (x) (y))
  f107 = refl
  f10 : (mul (y) (x)) ≡ (mul (x) (y))
  f10 = rw (λ ❌ → (❌)) (λ ❌ → (mul (x) (y))) (f107) (f76 (x) (y))
  f6 : (mul (y) (x)) ≡ (mul (x) (y))
  f6 = (f10)
  f5 : (mul (y) (x)) ≡ (mul (x) (y))
  f5 = (f6)


-- Manually specialising rw to rw-Fconst rw-Gconst rw-FGconst
test′ : ∀ x y → mul x y ≡ mul y x
test′ x y = maybe_sym f5 where
  f1 : ∀ x0 x1 x2 → (mul x0 (mul x1 x2)) ≡ (mul (mul x0 x1) x2)
  f1 x0 x1 x2 = maybe_sym (assoc x0 x1 x2)
  f2 : ∀ x0 → (mul (eps) x0) ≡ x0
  f2 x0 = maybe_sym (idl x0)
  f3 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f3 x0 = maybe_sym (sq x0)
  f7 : ∀ x0 x1 x2 → (mul x1 (mul x2 x0)) ≡ (mul (mul x1 x2) x0)
  f7 x0 x1 x2 = (f1 x1 x2 x0)
  f8 : ∀ x0 → (mul (eps) x0) ≡ x0
  f8 x0 = (f2 x0)
  f9 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f9 x0 = (f3 x0)
  f12 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ (mul (eps) x1)
  --f12 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (mul (❌) x1)) (f7 x1 x0 x0) (sym (f9 x0))
  f12 x0 x1 = rw-Fconst ((mul x0 (mul x0 x1))) (λ ❌ → (mul (❌) x1)) (f7 x1 x0 x0) (sym (f9 x0))
  f15 : ∀ x0 x1 → (eps) ≡ (mul x0 (mul x1 (mul x0 x1)))
  --f15 x0 x1 = rw (λ ❌ → (eps)) (λ ❌ → (❌)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))
  f15 x0 x1 = rw-Fconst ((eps)) (λ ❌ → (❌)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))

  f17 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ x1
  --f17 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (❌)) (f12 x0 x1) (f8 x1)
  f17 x0 x1 = rw-Fconst ((mul x0 (mul x0 x1))) (λ ❌ → (❌)) (f12 x0 x1) (f8 x1)
  f20 : ∀ x0 → (mul x0 (eps)) ≡ x0
  --f20 x0 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → x0) (f17 x0 x0) (sym (f9 x0))
  f20 x0 = rw-Gconst (λ ❌ → (mul x0 (❌))) (x0) (f17 x0 x0) (sym (f9 x0))

  f43 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ (mul x0 (eps))
  --f43 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (mul x0 (❌))) (sym (f17 x0 (mul x1 (mul x0 x1)))) (sym (f15 x0 x1))
  f43 x0 x1 = rw-Fconst ((mul x1 (mul x0 x1))) (λ ❌ → (mul x0 (❌))) (sym (f17 x0 (mul x1 (mul x0 x1)))) (sym (f15 x0 x1))
  f50 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ x0
  --f50 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (❌)) (f43 x0 x1) (f20 x0)
  f50 x0 x1 = rw-Fconst ((mul x1 (mul x0 x1))) (λ ❌ → (❌)) (f43 x0 x1) (f20 x0)
  f76 : ∀ x0 x1 → (mul x0 x1) ≡ (mul x1 x0)
  --f76 x0 x1 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → (mul x1 x0)) (f17 x0 (mul x1 x0)) (f50 x1 x0)
  f76 x0 x1 = rw-Gconst (λ ❌ → (mul x0 (❌))) ((mul x1 x0)) (f17 x0 (mul x1 x0)) (f50 x1 x0)
  f107 : (mul (x) (y)) ≡ (mul (x) (y))
  f107 = refl
  f10 : (mul (y) (x)) ≡ (mul (x) (y))
  --f10 = rw (λ ❌ → (❌)) (λ ❌ → (mul (x) (y))) (f107) (f76 (x) (y))
  f10 = rw-Gconst (λ x → x) (mul (x) (y)) f107 (f76 x y)
  f6 : (mul (y) (x)) ≡ (mul (x) (y))
  f6 = (f10)
  f5 : (mul (y) (x)) ≡ (mul (x) (y))
  f5 = (f6)

-- Manually specialising rw-Fconst rw-Gconst into rw-FconstGid and rw-GconstFid
test′′ : ∀ x y → mul x y ≡ mul y x
test′′ x y = maybe_sym f5 where
  f1 : ∀ x0 x1 x2 → (mul x0 (mul x1 x2)) ≡ (mul (mul x0 x1) x2)
  f1 x0 x1 x2 = maybe_sym (assoc x0 x1 x2)
  f2 : ∀ x0 → (mul (eps) x0) ≡ x0
  f2 x0 = maybe_sym (idl x0)
  f3 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f3 x0 = maybe_sym (sq x0)
  f7 : ∀ x0 x1 x2 → (mul x1 (mul x2 x0)) ≡ (mul (mul x1 x2) x0)
  f7 x0 x1 x2 = (f1 x1 x2 x0)
  f8 : ∀ x0 → (mul (eps) x0) ≡ x0
  f8 x0 = (f2 x0)
  f9 : ∀ x0 → (eps) ≡ (mul x0 x0)
  f9 x0 = (f3 x0)
  f12 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ (mul (eps) x1)
  --f12 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (mul (❌) x1)) (f7 x1 x0 x0) (sym (f9 x0))
  f12 x0 x1 = rw-Fconst ((mul x0 (mul x0 x1))) (λ ❌ → (mul (❌) x1)) (f7 x1 x0 x0) (sym (f9 x0))
  f15 : ∀ x0 x1 → (eps) ≡ (mul x0 (mul x1 (mul x0 x1)))
  --f15 x0 x1 = rw (λ ❌ → (eps)) (λ ❌ → (❌)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))
  --f15 x0 x1 = rw-Fconst ((eps)) (λ ❌ → (❌)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))
  f15 x0 x1 = rw-FconstGid ((eps)) (f9 (mul x0 x1)) (sym (f7 (mul x0 x1) x0 x1))

  f17 : ∀ x0 x1 → (mul x0 (mul x0 x1)) ≡ x1
  --f17 x0 x1 = rw (λ ❌ → (mul x0 (mul x0 x1))) (λ ❌ → (❌)) (f12 x0 x1) (f8 x1)
  --f17 x0 x1 = rw-Fconst ((mul x0 (mul x0 x1))) (λ ❌ → (❌)) (f12 x0 x1) (f8 x1)
  f17 x0 x1 = rw-FconstGid ((mul x0 (mul x0 x1))) (f12 x0 x1) (f8 x1)

  f20 : ∀ x0 → (mul x0 (eps)) ≡ x0
  --f20 x0 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → x0) (f17 x0 x0) (sym (f9 x0))
  f20 x0 = rw-Gconst (λ ❌ → (mul x0 (❌))) (x0) (f17 x0 x0) (sym (f9 x0))

  f43 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ (mul x0 (eps))
  --f43 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (mul x0 (❌))) (sym (f17 x0 (mul x1 (mul x0 x1)))) (sym (f15 x0 x1))
  f43 x0 x1 = rw-Fconst ((mul x1 (mul x0 x1))) (λ ❌ → (mul x0 (❌))) (sym (f17 x0 (mul x1 (mul x0 x1)))) (sym (f15 x0 x1))
  f50 : ∀ x0 x1 → (mul x1 (mul x0 x1)) ≡ x0
  --f50 x0 x1 = rw (λ ❌ → (mul x1 (mul x0 x1))) (λ ❌ → (❌)) (f43 x0 x1) (f20 x0)
  --f50 x0 x1 = rw-Fconst ((mul x1 (mul x0 x1))) (λ ❌ → (❌)) (f43 x0 x1) (f20 x0)
  f50 x0 x1 = rw-FconstGid ((mul x1 (mul x0 x1))) (f43 x0 x1) (f20 x0)
  f76 : ∀ x0 x1 → (mul x0 x1) ≡ (mul x1 x0)
  --f76 x0 x1 = rw (λ ❌ → (mul x0 (❌))) (λ ❌ → (mul x1 x0)) (f17 x0 (mul x1 x0)) (f50 x1 x0)
  f76 x0 x1 = rw-Gconst (λ ❌ → (mul x0 (❌))) ((mul x1 x0)) (f17 x0 (mul x1 x0)) (f50 x1 x0)
  f107 : (mul (x) (y)) ≡ (mul (x) (y))
  f107 = refl
  f10 : (mul (y) (x)) ≡ (mul (x) (y))
  --f10 = rw (λ ❌ → (❌)) (λ ❌ → (mul (x) (y))) (f107) (f76 (x) (y))
  --f10 = rw-Gconst (λ x → x) (mul (x) (y)) f107 (f76 x y)
  f10 = rw-GconstFid (mul (x) (y)) f107 (f76 x y)
  f6 : (mul (y) (x)) ≡ (mul (x) (y))
  f6 = (f10)
  f5 : (mul (y) (x)) ≡ (mul (x) (y))
  f5 = (f6)


-- If we normalise with rewrites, and manually split on
-- the outer trans, we get something that a human would write
test₃ : ∀ x y → mul x y ≡ mul y x
test₃ = λ x y →
  let
    t1 : y ≡ mul x (mul y x)
    t1 = sym (idl y)
       ⊡ cong (λ z → mul z y) (sym (sq y))
       ⊡ assoc y y y
       ⊡ cong (mul y) (sq y)
       ⊡ cong (mul y) (sym (sq (mul y x)) ⊡ assoc y x (mul y x))
       ⊡ sym (assoc y y (mul x (mul y x)))
       ⊡ cong (λ z → mul z (mul x (mul y x))) (sq y)
       ⊡ idl (mul x (mul y x))

    t2 : mul x (mul x (mul y x)) ≡ mul y x
    t2 = sym (assoc x x (mul y x))
       ⊡ cong (λ z → mul z (mul y x)) (sq x)
       ⊡ idl (mul y x)
  in cong (mul x) t1 ⊡ t2



-- This is probably what we want to see.
mul-y-xxy : ∀ x y → y ≡ mul x (mul x y)
mul-y-xxy x y = sym (idl _) 
              ⊡ cong (λ z → mul z y) (sym (sq x))
              ⊡ assoc _ _ _ 

mul-xy-xxyx : ∀ x y → mul x y ≡ mul x (mul x (mul y x))
mul-xy-xxyx x y = comm _ _ ⊡ mul-y-xxy _ _

test₄ : ∀ x y → mul x y ≡ mul y x
test₄ x y = mul-y-xxy y _ ⊡ sym (mul-xy-xxyx _ _)


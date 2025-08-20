open import Relation.Binary.PropositionalEquality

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

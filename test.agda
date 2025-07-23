import Examples
open Examples.Group
open import Relation.Binary.PropositionalEquality
open import Data.Empty using (⊥)

rw : ∀ {A : Set} {l r : A} → l ≡ r → ∀ (C : A → Set) → C l → C r
rw refl _ cl = cl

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
constructive : ∀ x y → mul x y ≡ mul y x
constructive x y = maybe_sym f5 where
  f108 : (Examples.Group.mul (x) (y)) ≡ (Examples.Group.mul (x) (y))
  f108 = refl
  f3 : ∀ (x0 : (Examples.Group.X)) → (Examples.Group.eps) ≡ (Examples.Group.mul x0 x0)
  f3 x0 = maybe_sym (Examples.Group.sq x0)
  f10 : ∀ (x0 : (Examples.Group.X)) → (Examples.Group.eps) ≡ (Examples.Group.mul x0 x0)
  f10 x0 = f3 x0
  f2 : ∀ (x0 : (Examples.Group.X)) → (Examples.Group.mul (Examples.Group.eps) x0) ≡ x0
  f2 x0 = maybe_sym (Examples.Group.idl x0)
  f9 : ∀ (x0 : (Examples.Group.X)) → (Examples.Group.mul (Examples.Group.eps) x0) ≡ x0
  f9 x0 = f2 x0
  f1 : ∀ (x0 : (Examples.Group.X)) → ∀ (x1 : (Examples.Group.X)) → ∀ (x2 : (Examples.Group.X)) → (Examples.Group.mul (Examples.Group.mul x0 x1) x2) ≡ (Examples.Group.mul x0 (Examples.Group.mul x1 x2))
  f1 x0 x1 x2 = maybe_sym (Examples.Group.assoc x0 x1 x2)
  f6 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) (x2 : (Examples.Group.X)) → (Examples.Group.mul (Examples.Group.mul x0 x1) x2) ≡ (Examples.Group.mul x0 (Examples.Group.mul x1 x2))
  f6 = f1
  f8 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) (x2 : (Examples.Group.X)) → (Examples.Group.mul (Examples.Group.mul x1 x2) x0) ≡ (Examples.Group.mul x1 (Examples.Group.mul x2 x0))
  f8 x0 x1 x2 = f6 x1 x2 x0
  f13 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.mul x0 (Examples.Group.mul x0 x1)) ≡ (Examples.Group.mul (Examples.Group.eps) x1)
  f13 x0 x1 = rw (sym (f10 x0)) (λ vampire_x → (Examples.Group.mul x0 (Examples.Group.mul x0 x1)) ≡ (Examples.Group.mul (vampire_x) x1)) (sym (f8 x1 x0 x0))
  f18 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.mul x0 (Examples.Group.mul x0 x1)) ≡ x1
  f18 x0 x1 = rw (f9 x1) (λ vampire_x → (Examples.Group.mul x0 (Examples.Group.mul x0 x1)) ≡ (vampire_x)) (f13 x0 x1)
  f21 : ∀ (x0 : (Examples.Group.X)) → (Examples.Group.mul x0 (Examples.Group.eps)) ≡ x0
  f21 x0 = rw (sym (f10 x0)) (λ vampire_x → (Examples.Group.mul x0 (vampire_x)) ≡ x0) (f18 x0 x0)
  f16 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.eps) ≡ (Examples.Group.mul x0 (Examples.Group.mul x1 (Examples.Group.mul x0 x1)))
  f16 x0 x1 = rw (f8 (Examples.Group.mul x0 x1) x0 x1) (λ vampire_x → (Examples.Group.eps) ≡ (vampire_x)) (f10 (Examples.Group.mul x0 x1))
  f44 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.mul x1 (Examples.Group.mul x0 x1)) ≡ (Examples.Group.mul x0 (Examples.Group.eps))
  f44 x0 x1 = rw (sym (f16 x0 x1)) (λ vampire_x → (Examples.Group.mul x1 (Examples.Group.mul x0 x1)) ≡ (Examples.Group.mul x0 (vampire_x))) (sym (f18 x0 (Examples.Group.mul x1 (Examples.Group.mul x0 x1))))
  f51 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.mul x1 (Examples.Group.mul x0 x1)) ≡ x0
  f51 x0 x1 = rw (f21 x0) (λ vampire_x → (Examples.Group.mul x1 (Examples.Group.mul x0 x1)) ≡ (vampire_x)) (f44 x0 x1)
  f77 : ∀ (x0 : (Examples.Group.X)) (x1 : (Examples.Group.X)) → (Examples.Group.mul x0 x1) ≡ (Examples.Group.mul x1 x0)
  f77 x0 x1 = rw (f51 x1 x0) (λ vampire_x → (Examples.Group.mul x0 (vampire_x)) ≡ (Examples.Group.mul x1 x0)) (f18 x0 (Examples.Group.mul x1 x0))
  f11 : (Examples.Group.mul (y) (x)) ≡ (Examples.Group.mul (x) (y))
  f11 = rw (f77 (x) (y)) (λ vampire_x → (vampire_x) ≡ (Examples.Group.mul (x) (y))) (f108)
  f7 : (Examples.Group.mul (y) (x)) ≡ (Examples.Group.mul (x) (y))
  f7 = f11
  f5 : (Examples.Group.mul (y) (x)) ≡ (Examples.Group.mul (x) (y))
  f5 = f7

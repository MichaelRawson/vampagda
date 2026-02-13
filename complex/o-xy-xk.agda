module complex.o-xy-xk where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties
open import Data.String using (String)
open import Data.List
open import Function

open import Smt
open import Extract

open import complex.defs
-- open import complex.c-plus-assoc
-- open import complex.c-mul-assoc
-- open import complex.c-plus-comm
import Algebra.Definitions as AlgebraDefinitions
open AlgebraDefinitions {A = ℂ} _≡_


ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k

private
  vamp-goal : String
  vamp-goal = print-prog (props

                          --++ [ kthm +ᶜ-assoc ]
                          --++ [ kthm *ᶜ-assoc ]
                          --++ [ kthm +ᶜ-comm ]
                          ++  [ kgoal ωᶜ-xy-xk ])

ωᶜ-xy-xk x y k = vampagda-f12451 where
  open import Agda.Builtin.Nat

  vampagda-f1 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ Agda.Builtin.Nat.Nat.zero x0) ≡ x0
  vampagda-f1 x0 = (_+_-clause-1 x0)
  vampagda-f2 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat.Nat.suc x0) x1) ≡ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat._+_ x0 x1))
  vampagda-f2 x0 x1 = (_+_-clause-2 x0 x1)
  vampagda-f4 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x0) x1) ≡ (Agda.Builtin.Nat._+_ x1 (Agda.Builtin.Nat._*_ x0 x1))
  vampagda-f4 x0 x1 = (_*_-clause-2 x0 x1)
  vampagda-f5 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) (x2 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat._+_ x1 x2)) ≡ (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._*_ x0 x1) (Agda.Builtin.Nat._*_ x0 x2))
  vampagda-f5 x0 x1 x2 = (Data.Nat.Properties.*-distribˡ-+ x0 x1 x2)
  vampagda-f7 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) (x2 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x0 x1) x2) ≡ (Agda.Builtin.Nat._+_ x0 (Agda.Builtin.Nat._+_ x1 x2))
  vampagda-f7 x0 x1 x2 = (Data.Nat.Properties.+-assoc x0 x1 x2)
  vampagda-f8 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) ≡ x0
  vampagda-f8 x0 = (Data.Nat.Properties.*-identityʳ x0)
  vampagda-f9 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x0)) (complex.defs.inv x0)) ≡ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))
  vampagda-f9 x0 = (complex.defs.inv-mul x0)
  vampagda-f11 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._*_ x0 x1) ≡ (complex.defs._*_ x1 x0)
  vampagda-f11 x0 x1 = (complex.defs.*ʳ-comm x0 x1)
  vampagda-f13 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs._*_ x0 x1) x2) ≡ (complex.defs._*_ x0 (complex.defs._*_ x1 x2))
  vampagda-f13 x0 x1 x2 = (complex.defs.*ʳ-assoc x0 x1 x2)
  vampagda-f15 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0) ≡ x0
  vampagda-f15 x0 = (complex.defs.*ʳ-idl x0)
  vampagda-f20 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (complex.defs.fromℕ (Agda.Builtin.Nat._*_ x0 x1)) ≡ (complex.defs._*_ (complex.defs.fromℕ x0) (complex.defs.fromℕ x1))
  vampagda-f20 x0 x1 = (complex.defs.fromℕ-* x0 x1)
  vampagda-f22 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.cos (complex.defs.-_ x0)) ≡ (complex.defs.cos x0)
  vampagda-f22 x0 = (complex.defs.cos[-x] x0)
  vampagda-f35 : (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y))))) → (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))))
  vampagda-f35 l0 = l0
  vampagda-f39 : (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) → (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))))
  vampagda-f39 l0 = (vampagda-f35 (sym l0))
  vampagda-f41 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ Agda.Builtin.Nat.Nat.zero x0) ≡ x0
  vampagda-f41 x0 = (vampagda-f1 x0)
  vampagda-f42 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat._+_ x0 x1)) ≡ (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat.Nat.suc x0) x1)
  vampagda-f42 x0 x1 = (sym (vampagda-f2 x0 x1))
  vampagda-f44 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ x1 (Agda.Builtin.Nat._*_ x0 x1)) ≡ (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x0) x1)
  vampagda-f44 x0 x1 = (sym (vampagda-f4 x0 x1))
  vampagda-f45 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) (x2 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._*_ x1 x2) (Agda.Builtin.Nat._*_ x1 x0)) ≡ (Agda.Builtin.Nat._*_ x1 (Agda.Builtin.Nat._+_ x2 x0))
  vampagda-f45 x0 x1 x2 = (sym (vampagda-f5 x1 x2 x0))
  vampagda-f47 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) (x2 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ x1 (Agda.Builtin.Nat._+_ x2 x0)) ≡ (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x1 x2) x0)
  vampagda-f47 x0 x1 x2 = (sym (vampagda-f7 x1 x2 x0))
  vampagda-f48 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) ≡ x0
  vampagda-f48 x0 = (vampagda-f8 x0)
  vampagda-f49 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x0)) (complex.defs.inv x0))
  vampagda-f49 x0 = (sym (vampagda-f9 x0))
  vampagda-f51 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._*_ x1 x0) ≡ (complex.defs._*_ x0 x1)
  vampagda-f51 x0 x1 = (vampagda-f11 x1 x0)
  vampagda-f53 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._*_ x1 (complex.defs._*_ x2 x0)) ≡ (complex.defs._*_ (complex.defs._*_ x1 x2) x0)
  vampagda-f53 x0 x1 x2 = (sym (vampagda-f13 x1 x2 x0))
  vampagda-f55 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0) ≡ x0
  vampagda-f55 x0 = (vampagda-f15 x0)
  vampagda-f60 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (complex.defs._*_ (complex.defs.fromℕ x0) (complex.defs.fromℕ x1)) ≡ (complex.defs.fromℕ (Agda.Builtin.Nat._*_ x0 x1))
  vampagda-f60 x0 x1 = (sym (vampagda-f20 x0 x1))
  vampagda-f62 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.cos x0) ≡ (complex.defs.cos (complex.defs.-_ x0))
  vampagda-f62 x0 = (sym (vampagda-f22 x0))
  vampagda-f74 : (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) → (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))))
  vampagda-f74 l0 = (vampagda-f39 l0)
  sF0 = (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)
  vampagda-f75 : (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero) ≡ sF0
  vampagda-f75 = refl
  sF1 = (Agda.Builtin.Nat.Nat.suc sF0)
  vampagda-f76 : (Agda.Builtin.Nat.Nat.suc sF0) ≡ sF1
  vampagda-f76 = refl
  sF2 = (complex.defs.fromℕ sF1)
  vampagda-f77 : (complex.defs.fromℕ sF1) ≡ sF2
  vampagda-f77 = refl
  sF3 = (complex.defs._*_ sF2 complex.defs.π)
  vampagda-f78 : (complex.defs._*_ sF2 complex.defs.π) ≡ sF3
  vampagda-f78 = refl
  sF4 = (complex.defs.fromℕ k)
  vampagda-f79 : (complex.defs.fromℕ k) ≡ sF4
  vampagda-f79 = refl
  sF5 = (complex.defs._*_ sF3 sF4)
  vampagda-f80 : (complex.defs._*_ sF3 sF4) ≡ sF5
  vampagda-f80 = refl
  sF6 = (complex.defs.inv y)
  vampagda-f81 : (complex.defs.inv y) ≡ sF6
  vampagda-f81 = refl
  sF7 = (complex.defs._*_ sF5 sF6)
  vampagda-f82 : (complex.defs._*_ sF5 sF6) ≡ sF7
  vampagda-f82 = refl
  sF8 = (complex.defs.-_ sF7)
  vampagda-f83 : (complex.defs.-_ sF7) ≡ sF8
  vampagda-f83 = refl
  sF9 = (complex.defs.cos sF8)
  vampagda-f84 : (complex.defs.cos sF8) ≡ sF9
  vampagda-f84 = refl
  sF10 = (complex.defs.sin sF8)
  vampagda-f85 : (complex.defs.sin sF8) ≡ sF10
  vampagda-f85 = refl
  sF11 = (complex.defs.ℂ._+_i sF9 sF10)
  vampagda-f86 : (complex.defs.ℂ._+_i sF9 sF10) ≡ sF11
  vampagda-f86 = refl
  sF12 = (Agda.Builtin.Nat._*_ x k)
  vampagda-f87 : (Agda.Builtin.Nat._*_ x k) ≡ sF12
  vampagda-f87 = refl
  sF13 = (Agda.Builtin.Nat._+_ k sF12)
  vampagda-f88 : (Agda.Builtin.Nat._+_ k sF12) ≡ sF13
  vampagda-f88 = refl
  sF14 = (complex.defs.fromℕ sF13)
  vampagda-f89 : (complex.defs.fromℕ sF13) ≡ sF14
  vampagda-f89 = refl
  sF15 = (complex.defs._*_ sF3 sF14)
  vampagda-f90 : (complex.defs._*_ sF3 sF14) ≡ sF15
  vampagda-f90 = refl
  sF16 = (Agda.Builtin.Nat._+_ x y)
  vampagda-f91 : (Agda.Builtin.Nat._+_ x y) ≡ sF16
  vampagda-f91 = refl
  sF17 = (Agda.Builtin.Nat._*_ x y)
  vampagda-f92 : (Agda.Builtin.Nat._*_ x y) ≡ sF17
  vampagda-f92 = refl
  sF18 = (Agda.Builtin.Nat._+_ sF16 sF17)
  vampagda-f93 : (Agda.Builtin.Nat._+_ sF16 sF17) ≡ sF18
  vampagda-f93 = refl
  sF19 = (complex.defs.inv sF18)
  vampagda-f94 : (complex.defs.inv sF18) ≡ sF19
  vampagda-f94 = refl
  sF20 = (complex.defs._*_ sF15 sF19)
  vampagda-f95 : (complex.defs._*_ sF15 sF19) ≡ sF20
  vampagda-f95 = refl
  sF21 = (complex.defs.-_ sF20)
  vampagda-f96 : (complex.defs.-_ sF20) ≡ sF21
  vampagda-f96 = refl
  sF22 = (complex.defs.cos sF21)
  vampagda-f97 : (complex.defs.cos sF21) ≡ sF22
  vampagda-f97 = refl
  sF23 = (complex.defs.sin sF21)
  vampagda-f98 : (complex.defs.sin sF21) ≡ sF23
  vampagda-f98 = refl
  sF24 = (complex.defs.ℂ._+_i sF22 sF23)
  vampagda-f99 : (complex.defs.ℂ._+_i sF22 sF23) ≡ sF24
  vampagda-f99 = refl
  vampagda-f100 : sF11 ≡ sF24 → (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))))
  vampagda-f100 l0 = ? -- definition_folding(['vampagda-f74','vampagda-f99','vampagda-f98','vampagda-f96','vampagda-f95','vampagda-f94','vampagda-f93','vampagda-f92','vampagda-f91','vampagda-f90','vampagda-f89','vampagda-f88','vampagda-f87','vampagda-f78','vampagda-f77','vampagda-f76','vampagda-f75','vampagda-f97','vampagda-f96','vampagda-f95','vampagda-f94','vampagda-f93','vampagda-f92','vampagda-f91','vampagda-f90','vampagda-f89','vampagda-f88','vampagda-f87','vampagda-f78','vampagda-f77','vampagda-f76','vampagda-f75','vampagda-f86','vampagda-f85','vampagda-f83','vampagda-f82','vampagda-f81','vampagda-f80','vampagda-f79','vampagda-f78','vampagda-f77','vampagda-f76','vampagda-f75','vampagda-f84','vampagda-f83','vampagda-f82','vampagda-f81','vampagda-f80','vampagda-f79','vampagda-f78','vampagda-f77','vampagda-f76','vampagda-f75'])
  vampagda-f101 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs._*_ (complex.defs.inv x0) (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x0)))
  vampagda-f101 x0 = (trans (vampagda-f49 x0) (vampagda-f51 (complex.defs.inv x0) (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x0))))
  vampagda-f103 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs._*_ (complex.defs.inv x0) (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x0))) ≡ (complex.defs.fromℕ sF0)
  vampagda-f103 x0 = (trans (sym (vampagda-f101 x0)) (cong (λ ❌ → (complex.defs.fromℕ ❌)) vampagda-f75))
  vampagda-f106 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ x0 sF0) ≡ x0
  vampagda-f106 x0 = (trans (cong (λ ❌ → (Agda.Builtin.Nat._*_ x0 ❌)) (sym vampagda-f75)) (vampagda-f48 x0))
  vampagda-f107 : (complex.defs.cos sF8) ≡ (complex.defs.cos sF7)
  vampagda-f107 = (trans (cong (λ ❌ → (complex.defs.cos ❌)) (sym vampagda-f83)) (sym (vampagda-f62 sF7)))
  vampagda-f108 : (complex.defs.cos sF21) ≡ (complex.defs.cos sF20)
  vampagda-f108 = (trans (cong (λ ❌ → (complex.defs.cos ❌)) (sym vampagda-f96)) (sym (vampagda-f62 sF20)))
  vampagda-f109 : sF22 ≡ (complex.defs.cos sF20)
  vampagda-f109 = (trans (sym vampagda-f97) vampagda-f108)
  vampagda-f110 : sF9 ≡ (complex.defs.cos sF7)
  vampagda-f110 = (trans (sym vampagda-f84) vampagda-f107)
  vampagda-f131 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ sF0) x0) ≡ x0
  vampagda-f131 x0 = (trans (cong (λ ❌ → (complex.defs._*_ (complex.defs.fromℕ ❌) x0)) (sym vampagda-f75)) (vampagda-f55 x0))
  vampagda-f302 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat._+_ Agda.Builtin.Nat.Nat.zero x0)) ≡ (Agda.Builtin.Nat._+_ sF0 x0)
  vampagda-f302 x0 = (trans (vampagda-f42 Agda.Builtin.Nat.Nat.zero x0) (cong (λ ❌ → (Agda.Builtin.Nat._+_ ❌ x0)) vampagda-f75))
  vampagda-f313 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat.Nat.suc x0) ≡ (Agda.Builtin.Nat._+_ sF0 x0)
  vampagda-f313 x0 = (trans (cong (λ ❌ → (Agda.Builtin.Nat.Nat.suc ❌)) (sym (vampagda-f41 x0))) (vampagda-f302 x0))
  vampagda-f442 : (complex.defs.fromℕ sF0) ≡ (complex.defs._*_ sF6 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)))
  vampagda-f442 = (trans (sym (vampagda-f103 y)) (cong (λ ❌ → (complex.defs._*_ ❌ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)))) vampagda-f81))
  vampagda-f443 : (complex.defs.fromℕ sF0) ≡ (complex.defs._*_ sF19 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))
  vampagda-f443 = (trans (sym (vampagda-f103 sF18)) (cong (λ ❌ → (complex.defs._*_ ❌ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))) vampagda-f94))
  vampagda-f621 : (Agda.Builtin.Nat._+_ k sF12) ≡ (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) k)
  vampagda-f621 = (trans (cong (λ ❌ → (Agda.Builtin.Nat._+_ k ❌)) (sym vampagda-f87)) (vampagda-f44 x k))
  vampagda-f622 : (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) y) ≡ (Agda.Builtin.Nat._+_ y sF17)
  vampagda-f622 = (trans (sym (vampagda-f44 x y)) (cong (λ ❌ → (Agda.Builtin.Nat._+_ y ❌)) vampagda-f92))
  vampagda-f645 : sF13 ≡ (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) k)
  vampagda-f645 = (trans (sym vampagda-f88) vampagda-f621)
  vampagda-f845 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs.fromℕ (Agda.Builtin.Nat._*_ x0 k)) ≡ (complex.defs._*_ (complex.defs.fromℕ x0) sF4)
  vampagda-f845 x0 = (trans (sym (vampagda-f60 x0 k)) (cong (λ ❌ → (complex.defs._*_ (complex.defs.fromℕ x0) ❌)) vampagda-f79))
  vampagda-f862 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs._*_ sF4 (complex.defs.fromℕ x0)) ≡ (complex.defs.fromℕ (Agda.Builtin.Nat._*_ x0 k))
  vampagda-f862 x0 = (trans (sym (vampagda-f51 sF4 (complex.defs.fromℕ x0))) (sym (vampagda-f845 x0)))
  vampagda-f1369 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ x (Agda.Builtin.Nat._+_ y x0)) ≡ (Agda.Builtin.Nat._+_ sF16 x0)
  vampagda-f1369 x0 = (trans (vampagda-f47 x0 x y) (cong (λ ❌ → (Agda.Builtin.Nat._+_ ❌ x0)) vampagda-f91))
  vampagda-f1605 : (complex.defs.fromℕ sF13) ≡ (complex.defs._*_ sF4 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x)))
  vampagda-f1605 = (trans (cong (λ ❌ → (complex.defs.fromℕ ❌)) vampagda-f645) (sym (vampagda-f862 (Agda.Builtin.Nat.Nat.suc x))))
  vampagda-f1639 : sF14 ≡ (complex.defs._*_ sF4 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x)))
  vampagda-f1639 = (trans (sym vampagda-f89) vampagda-f1605)
  vampagda-f2440 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF3 (complex.defs._*_ sF4 x0)) ≡ (complex.defs._*_ sF5 x0)
  vampagda-f2440 x0 = (trans (vampagda-f53 x0 sF3 sF4) (cong (λ ❌ → (complex.defs._*_ ❌ x0)) vampagda-f80))
  vampagda-f2445 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF5 (complex.defs._*_ sF6 x0)) ≡ (complex.defs._*_ sF7 x0)
  vampagda-f2445 x0 = (trans (vampagda-f53 x0 sF5 sF6) (cong (λ ❌ → (complex.defs._*_ ❌ x0)) vampagda-f82))
  vampagda-f2446 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ sF0) x0) ≡ (complex.defs._*_ sF6 (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)) x0))
  vampagda-f2446 x0 = (trans (cong (λ ❌ → (complex.defs._*_ ❌ x0)) vampagda-f442) (sym (vampagda-f53 x0 sF6 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)))))
  vampagda-f2449 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ sF0) x0) ≡ (complex.defs._*_ sF19 (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)) x0))
  vampagda-f2449 x0 = (trans (cong (λ ❌ → (complex.defs._*_ ❌ x0)) vampagda-f443) (sym (vampagda-f53 x0 sF19 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))))
  vampagda-f2456 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF19 (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)) x0)) ≡ x0
  vampagda-f2456 x0 = (trans (sym (vampagda-f2449 x0)) (vampagda-f131 x0))
  vampagda-f2457 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF6 (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)) x0)) ≡ x0
  vampagda-f2457 x0 = (trans (sym (vampagda-f2446 x0)) (vampagda-f131 x0))
  vampagda-f2496 : (complex.defs._*_ sF3 sF14) ≡ (complex.defs._*_ sF5 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x)))
  vampagda-f2496 = (trans (cong (λ ❌ → (complex.defs._*_ sF3 ❌)) vampagda-f1639) (vampagda-f2440 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x))))
  vampagda-f2503 : sF15 ≡ (complex.defs._*_ sF5 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x)))
  vampagda-f2503 = (trans (sym vampagda-f90) vampagda-f2496)
  vampagda-f2538 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF19 (complex.defs._*_ x0 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))) ≡ x0
  vampagda-f2538 x0 = (trans (cong (λ ❌ → (complex.defs._*_ sF19 ❌)) (sym (vampagda-f51 x0 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18))))) (vampagda-f2456 x0))
  vampagda-f2545 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ sF6 (complex.defs._*_ x0 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y)))) ≡ x0
  vampagda-f2545 x0 = (trans (cong (λ ❌ → (complex.defs._*_ sF6 ❌)) (sym (vampagda-f51 x0 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc y))))) (vampagda-f2457 x0))
  vampagda-f2648 : ∀ (x0 : Agda.Builtin.Nat.Nat) → (complex.defs.fromℕ x0) ≡ (complex.defs._*_ sF6 (complex.defs.fromℕ (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat.Nat.suc y))))
  vampagda-f2648 x0 = (trans (sym (vampagda-f2545 (complex.defs.fromℕ x0))) (cong (λ ❌ → (complex.defs._*_ sF6 ❌)) (vampagda-f60 x0 (Agda.Builtin.Nat.Nat.suc y))))
  vampagda-f2783 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._+_ x0 (Agda.Builtin.Nat._*_ x0 x1)) ≡ (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat._+_ sF0 x1))
  vampagda-f2783 x0 x1 = (trans (cong (λ ❌ → (Agda.Builtin.Nat._+_ ❌ (Agda.Builtin.Nat._*_ x0 x1))) (sym (vampagda-f106 x0))) (vampagda-f45 x1 x0 sF0))
  vampagda-f2832 : ∀ (x0 : Agda.Builtin.Nat.Nat) (x1 : Agda.Builtin.Nat.Nat) → (Agda.Builtin.Nat._*_ x0 (Agda.Builtin.Nat.Nat.suc x1)) ≡ (Agda.Builtin.Nat._+_ x0 (Agda.Builtin.Nat._*_ x0 x1))
  vampagda-f2832 x0 x1 = (trans (cong (λ ❌ → (Agda.Builtin.Nat._*_ x0 ❌)) (vampagda-f313 x1)) (sym (vampagda-f2783 x0 x1)))
  vampagda-f4287 : (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) (Agda.Builtin.Nat.Nat.suc y)) ≡ (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat.Nat.suc x) (Agda.Builtin.Nat._+_ y sF17))
  vampagda-f4287 = (trans (vampagda-f2832 (Agda.Builtin.Nat.Nat.suc x) y) (cong (λ ❌ → (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat.Nat.suc x) ❌)) vampagda-f622))
  vampagda-f4330 : (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) (Agda.Builtin.Nat.Nat.suc y)) ≡ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat._+_ x (Agda.Builtin.Nat._+_ y sF17)))
  vampagda-f4330 = (trans vampagda-f4287 (sym (vampagda-f42 x (Agda.Builtin.Nat._+_ y sF17))))
  vampagda-f4341 : (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat._+_ sF16 sF17)) ≡ (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) (Agda.Builtin.Nat.Nat.suc y))
  vampagda-f4341 = (trans (cong (λ ❌ → (Agda.Builtin.Nat.Nat.suc ❌)) (sym (vampagda-f1369 sF17))) (sym vampagda-f4330))
  vampagda-f4344 : (Agda.Builtin.Nat.Nat.suc sF18) ≡ (Agda.Builtin.Nat._*_ (Agda.Builtin.Nat.Nat.suc x) (Agda.Builtin.Nat.Nat.suc y))
  vampagda-f4344 = (trans (cong (λ ❌ → (Agda.Builtin.Nat.Nat.suc ❌)) (sym vampagda-f93)) vampagda-f4341)
  vampagda-f12128 : (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x)) ≡ (complex.defs._*_ sF6 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))
  vampagda-f12128 = (trans (vampagda-f2648 (Agda.Builtin.Nat.Nat.suc x)) (cong (λ ❌ → (complex.defs._*_ sF6 (complex.defs.fromℕ ❌))) (sym vampagda-f4344)))
  vampagda-f12141 : (complex.defs._*_ sF5 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc x))) ≡ (complex.defs._*_ sF7 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))
  vampagda-f12141 = (trans (cong (λ ❌ → (complex.defs._*_ sF5 ❌)) vampagda-f12128) (vampagda-f2445 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18))))
  vampagda-f12145 : sF15 ≡ (complex.defs._*_ sF7 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc sF18)))
  vampagda-f12145 = (trans vampagda-f2503 vampagda-f12141)
  vampagda-f12157 : sF7 ≡ (complex.defs._*_ sF19 sF15)
  vampagda-f12157 = (trans (sym (vampagda-f2538 sF7)) (cong (λ ❌ → (complex.defs._*_ sF19 ❌)) (sym vampagda-f12145)))
  vampagda-f12163 : sF7 ≡ (complex.defs._*_ sF15 sF19)
  vampagda-f12163 = (trans vampagda-f12157 (vampagda-f51 sF15 sF19))
  vampagda-f12166 : sF7 ≡ sF20
  vampagda-f12166 = (trans vampagda-f12163 vampagda-f95)
  vampagda-f12395 : (complex.defs.-_ sF7) ≡ sF21
  vampagda-f12395 = (trans (cong (λ ❌ → (complex.defs.-_ ❌)) vampagda-f12166) vampagda-f96)
  vampagda-f12396 : sF22 ≡ (complex.defs.cos sF7)
  vampagda-f12396 = (trans vampagda-f109 (cong (λ ❌ → (complex.defs.cos ❌)) (sym vampagda-f12166)))
  vampagda-f12410 : sF9 ≡ sF22
  vampagda-f12410 = (trans vampagda-f110 (sym vampagda-f12396))
  vampagda-f12411 : sF8 ≡ sF21
  vampagda-f12411 = (trans (sym vampagda-f83) vampagda-f12395)
  vampagda-f12415 : (complex.defs.sin sF8) ≡ sF23
  vampagda-f12415 = (trans (cong (λ ❌ → (complex.defs.sin ❌)) vampagda-f12411) vampagda-f98)
  vampagda-f12430 : sF10 ≡ sF23
  vampagda-f12430 = (trans (sym vampagda-f85) vampagda-f12415)
  vampagda-f12438 : sF24 ≡ (complex.defs.ℂ._+_i sF22 sF10)
  vampagda-f12438 = (trans (sym vampagda-f99) (cong (λ ❌ → (complex.defs.ℂ._+_i sF22 ❌)) (sym vampagda-f12430)))
  vampagda-f12449 : (complex.defs.ℂ._+_i sF9 sF10) ≡ sF24
  vampagda-f12449 = (trans (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ sF10)) vampagda-f12410) (sym vampagda-f12438))
  vampagda-f12450 : sF11 ≡ sF24
  vampagda-f12450 = (trans (sym vampagda-f86) vampagda-f12449)
  vampagda-f12451 : (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y)))))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ (Agda.Builtin.Nat._+_ k (Agda.Builtin.Nat._*_ x k)))) (complex.defs.inv (Agda.Builtin.Nat._+_ (Agda.Builtin.Nat._+_ x y) (Agda.Builtin.Nat._*_ x y))))))) ≡ (complex.defs.ℂ._+_i (complex.defs.cos (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))) (complex.defs.sin (complex.defs.-_ (complex.defs._*_ (complex.defs._*_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) complex.defs.π) (complex.defs.fromℕ k)) (complex.defs.inv y)))))
  vampagda-f12451 = (vampagda-f100 vampagda-f12450)
  



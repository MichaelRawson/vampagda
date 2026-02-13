module complex.c-plus-linv where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.String using (String)
open import Data.List
open import Function hiding (LeftInverse)

open import Smt
open import Extract

open import complex.defs
import Algebra.Definitions as AlgebraDefinitions
open AlgebraDefinitions {A = ℂ} _≡_


+ᶜ-linv : LeftInverse 𝟘ᶜ -ᶜ_ _+ᶜ_


vamp-goal : String
vamp-goal = print-prog (props ++ [ kgoal +ᶜ-linv ])


+ᶜ-linv x =  vampagda-f111 where
  open import Agda.Builtin.Nat
  vampagda-f16 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.-_ x0) x0) ≡ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)
  vampagda-f16 x0 = (complex.defs.+ʳ-inv x0)
  vampagda-f34 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f34 l0 = l0
  vampagda-f38 : (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f38 l0 = (vampagda-f34 (sym l0))
  vampagda-f55 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._+_ (complex.defs.-_ x0) x0)
  vampagda-f55 x0 = (sym (vampagda-f16 x0))
  vampagda-f72 : (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f72 l0 = (vampagda-f38 l0)
  vampagda-f106 : (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f106 l0 = (vampagda-f72 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) ❌)) (vampagda-f55 (complex.defs.im x)))))
  vampagda-f110 : (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f110 l0 = (vampagda-f106 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))) (vampagda-f55 (complex.defs.re x)))))
  vampagda-f111 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs.re x)) (complex.defs.re x)) (complex.defs._+_ (complex.defs.-_ (complex.defs.im x)) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f111 = (vampagda-f110 refl)

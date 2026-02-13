module complex.c-plus-assoc where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.String using (String)
open import Data.List
open import Function

open import Smt
open import Extract

open import complex.defs
import Algebra.Definitions as AlgebraDefinitions
open AlgebraDefinitions {A = ℂ} _≡_

+ᶜ-assoc : Associative _+ᶜ_

private
  vamp-goal : String
  vamp-goal = print-prog (props ++ [ kgoal +ᶜ-assoc ])

+ᶜ-assoc x y z = vampagda-f77 where
  vampagda-f12 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs._+_ x0 x1) x2) ≡ (complex.defs._+_ x0 (complex.defs._+_ x1 x2))
  vampagda-f12 x0 x1 x2 = (complex.defs.+ʳ-assoc x0 x1 x2)
  vampagda-f33 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f33 l0 = l0
  vampagda-f37 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f37 l0 = (vampagda-f33 (sym l0))
  vampagda-f50 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._+_ x1 (complex.defs._+_ x2 x0)) ≡ (complex.defs._+_ (complex.defs._+_ x1 x2) x0)
  vampagda-f50 x0 x1 x2 = (sym (vampagda-f12 x1 x2 x0))
  vampagda-f70 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f70 l0 = (vampagda-f37 l0)
  vampagda-f73 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f73 l0 = (vampagda-f70 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z)))) (vampagda-f50 (complex.defs.re z) (complex.defs.re x) (complex.defs.re y)))))
  vampagda-f76 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f76 l0 = (vampagda-f73 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) ❌)) (vampagda-f50 (complex.defs.im z) (complex.defs.im x) (complex.defs.im y)))))
  vampagda-f77 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs.re z)) (complex.defs._+_ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)) (complex.defs.im z))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs._+_ (complex.defs.re y) (complex.defs.re z))) (complex.defs._+_ (complex.defs.im x) (complex.defs._+_ (complex.defs.im y) (complex.defs.im z))))
  vampagda-f77 = (vampagda-f76 refl)

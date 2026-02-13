module complex.c-plus-comm where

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

+ᶜ-comm : Commutative _+ᶜ_

private
  vamp-goal : String
  vamp-goal = print-prog (props ++ [ kgoal +ᶜ-comm ])

+ᶜ-comm x y = vampagda-f89 where
  vampagda-f10 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x0 x1) ≡ (complex.defs._+_ x1 x0)
  vampagda-f10 x0 x1 = (complex.defs.+ʳ-comm x0 x1)
  vampagda-f33 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f33 l0 = l0
  vampagda-f37 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f37 l0 = (vampagda-f33 (sym l0))
  vampagda-f48 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x1 x0) ≡ (complex.defs._+_ x0 x1)
  vampagda-f48 x0 x1 = (vampagda-f10 x1 x0)
  vampagda-f70 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f70 l0 = (vampagda-f37 l0)
  vampagda-f87 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f87 l0 = (vampagda-f70 (trans (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) ❌)) (vampagda-f48 (complex.defs.im x) (complex.defs.im y))) (sym l0)))
  vampagda-f88 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f88 l0 = (vampagda-f87 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)))) (sym (vampagda-f48 (complex.defs.re x) (complex.defs.re y))))))
  vampagda-f89 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f89 = (vampagda-f88 refl)

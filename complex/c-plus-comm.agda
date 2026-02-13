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



+ᶜ-comm x y = vampagda-f51 where
  vampagda-f10 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x0 x1) ≡ (complex.defs._+_ x1 x0)
  vampagda-f10 x0 x1 = (complex.defs.+ʳ-comm x0 x1)
  vampagda-f35 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f35 l0 = l0
  vampagda-f39 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f39 l0 = (vampagda-f35 (sym l0))
  vampagda-f40 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f40 l0 = (vampagda-f39 l0)
  vampagda-f43 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x1 x0) ≡ (complex.defs._+_ x0 x1)
  vampagda-f43 x0 x1 = (vampagda-f10 x1 x0)
  vampagda-f49 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f49 l0 = (vampagda-f40 (trans (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) ❌)) (vampagda-f43 (complex.defs.im x) (complex.defs.im y))) (sym l0)))
  vampagda-f50 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f50 l0 = (vampagda-f49 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs.im y)))) (sym (vampagda-f43 (complex.defs.re x) (complex.defs.re y))))))
  vampagda-f51 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.re y)) (complex.defs._+_ (complex.defs.im x) (complex.defs.im y))) ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re y) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im y) (complex.defs.im x)))
  vampagda-f51 = (vampagda-f50 refl)

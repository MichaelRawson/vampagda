module complex.c-mul-idl where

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

*ᶜ-idl : LeftIdentity 𝟙ᶜ _*ᶜ_

private
  vamp-goal : String
  vamp-goal = print-prog (props
                          ++  [ kgoal *ᶜ-idl ])


*ᶜ-idl x = vampagda-f3115 where
  open import Agda.Builtin.Nat
  vampagda-f10 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x0 x1) ≡ (complex.defs._+_ x1 x0)
  vampagda-f10 x0 x1 = (complex.defs.+ʳ-comm x0 x1)
  vampagda-f11 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._*_ x0 x1) ≡ (complex.defs._*_ x1 x0)
  vampagda-f11 x0 x1 = (complex.defs.*ʳ-comm x0 x1)
  vampagda-f12 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs._+_ x0 x1) x2) ≡ (complex.defs._+_ x0 (complex.defs._+_ x1 x2))
  vampagda-f12 x0 x1 x2 = (complex.defs.+ʳ-assoc x0 x1 x2)
  vampagda-f14 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0) ≡ x0
  vampagda-f14 x0 = (complex.defs.+ʳ-idl x0)
  vampagda-f15 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0) ≡ x0
  vampagda-f15 x0 = (complex.defs.*ʳ-idl x0)
  vampagda-f16 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.-_ x0) x0) ≡ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)
  vampagda-f16 x0 = (complex.defs.+ʳ-inv x0)
  vampagda-f17 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._*_ x0 (complex.defs._+_ x1 x2)) ≡ (complex.defs._+_ (complex.defs._*_ x0 x1) (complex.defs._*_ x0 x2))
  vampagda-f17 x0 x1 x2 = (complex.defs.*ʳ-+-distl x0 x1 x2)
  vampagda-f29 : ∀ (x0 : complex.defs.ℂ) → x0 ≡ (complex.defs.ℂ._+_i (complex.defs.re x0) (complex.defs.im x0))
  vampagda-f29 x0 = (complex.defs.complex-eta x0)
  vampagda-f34 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f34 l0 = l0
  vampagda-f38 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f38 l0 = (vampagda-f34 (sym l0))
  vampagda-f49 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x1 x0) ≡ (complex.defs._+_ x0 x1)
  vampagda-f49 x0 x1 = (vampagda-f10 x1 x0)
  vampagda-f50 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._*_ x1 x0) ≡ (complex.defs._*_ x0 x1)
  vampagda-f50 x0 x1 = (vampagda-f11 x1 x0)
  vampagda-f51 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._+_ x1 (complex.defs._+_ x2 x0)) ≡ (complex.defs._+_ (complex.defs._+_ x1 x2) x0)
  vampagda-f51 x0 x1 x2 = (sym (vampagda-f12 x1 x2 x0))
  vampagda-f53 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0) ≡ x0
  vampagda-f53 x0 = (vampagda-f14 x0)
  vampagda-f54 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0) ≡ x0
  vampagda-f54 x0 = (vampagda-f15 x0)
  vampagda-f55 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._+_ (complex.defs.-_ x0) x0)
  vampagda-f55 x0 = (sym (vampagda-f16 x0))
  vampagda-f56 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) (x2 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs._*_ x1 x2) (complex.defs._*_ x1 x0)) ≡ (complex.defs._*_ x1 (complex.defs._+_ x2 x0))
  vampagda-f56 x0 x1 x2 = (sym (vampagda-f17 x1 x2 x0))
  vampagda-f68 : ∀ (x0 : complex.defs.ℂ) → (complex.defs.ℂ._+_i (complex.defs.re x0) (complex.defs.im x0)) ≡ x0
  vampagda-f68 x0 = (sym (vampagda-f29 x0))
  vampagda-f72 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f72 l0 = (vampagda-f38 l0)
  vampagda-f73 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f73 l0 = (vampagda-f72 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ ❌ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f54 (complex.defs.im x))))))
  vampagda-f76 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._+_ x0 (complex.defs.-_ x0))
  vampagda-f76 x0 = (trans (vampagda-f55 x0) (vampagda-f49 x0 (complex.defs.-_ x0)))
  vampagda-f78 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x))) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f78 l0 = (vampagda-f73 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f49 (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)))))))
  vampagda-f79 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f79 l0 = (vampagda-f78 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ❌) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f54 (complex.defs.re x))))))
  vampagda-f80 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f80 l0 = (vampagda-f79 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f49 (complex.defs.re x) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))))))))
  vampagda-f92 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ x0
  vampagda-f92 x0 = (trans (sym (vampagda-f49 x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))) (vampagda-f53 x0))
  vampagda-f100 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._*_ x0 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero))) ≡ x0
  vampagda-f100 x0 = (trans (vampagda-f50 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0) (vampagda-f54 x0))
  vampagda-f104 : (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs.-_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f104 = (trans (vampagda-f76 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) (vampagda-f53 (complex.defs.-_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))))
  vampagda-f751 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x1) ≡ (complex.defs._+_ x0 (complex.defs._+_ (complex.defs.-_ x0) x1))
  vampagda-f751 x0 x1 = (trans (cong (λ ❌ → (complex.defs._+_ ❌ x1)) (vampagda-f76 x0)) (sym (vampagda-f51 x1 x0 (complex.defs.-_ x0))))
  vampagda-f760 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._+_ x0 (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ x0 x1))))
  vampagda-f760 x0 x1 = (trans (vampagda-f76 (complex.defs._+_ x0 x1)) (sym (vampagda-f51 (complex.defs.-_ (complex.defs._+_ x0 x1)) x0 x1)))
  vampagda-f762 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs._+_ (complex.defs.-_ x0) x1)) ≡ x1
  vampagda-f762 x0 x1 = (trans (sym (vampagda-f751 x0 x1)) (vampagda-f53 x1))
  vampagda-f768 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs.-_ (complex.defs.-_ x0))
  vampagda-f768 x0 = (trans (cong (λ ❌ → (complex.defs._+_ x0 ❌)) (vampagda-f76 (complex.defs.-_ x0))) (vampagda-f762 x0 (complex.defs.-_ (complex.defs.-_ x0))))
  vampagda-f779 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.-_ (complex.defs.-_ x0)) ≡ x0
  vampagda-f779 x0 = (trans (sym (vampagda-f768 x0)) (vampagda-f92 x0))
  vampagda-f944 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._*_ x1 x0) ≡ (complex.defs._+_ (complex.defs._*_ x1 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) (complex.defs._*_ x1 x0))
  vampagda-f944 x0 x1 = (trans (cong (λ ❌ → (complex.defs._*_ x1 ❌)) (sym (vampagda-f53 x0))) (sym (vampagda-f56 x0 x1 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))))
  vampagda-f1863 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ (complex.defs.-_ x0) x1)))
  vampagda-f1863 x0 x1 = (trans (cong (λ ❌ → (complex.defs._+_ x0 ❌)) (vampagda-f760 (complex.defs.-_ x0) x1)) (vampagda-f762 x0 (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ (complex.defs.-_ x0) x1)))))
  vampagda-f1870 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ (complex.defs.-_ x0) x1))) ≡ x0
  vampagda-f1870 x0 x1 = (trans (sym (vampagda-f1863 x0 x1)) (vampagda-f92 x0))
  vampagda-f1909 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs.-_ x0) ≡ (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ x0 x1)))
  vampagda-f1909 x0 x1 = (trans (sym (vampagda-f1870 (complex.defs.-_ x0) x1)) (cong (λ ❌ → (complex.defs._+_ x1 (complex.defs.-_ (complex.defs._+_ ❌ x1)))) (vampagda-f779 x0)))
  vampagda-f2065 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs.-_ x1) ≡ (complex.defs._+_ x0 (complex.defs.-_ (complex.defs._+_ x0 x1)))
  vampagda-f2065 x0 x1 = (trans (vampagda-f1909 x1 x0) (cong (λ ❌ → (complex.defs._+_ x0 (complex.defs.-_ ❌))) (vampagda-f49 x0 x1)))
  vampagda-f2529 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) x0) ≡ x0
  vampagda-f2529 x0 = (trans (trans (cong (λ ❌ → (complex.defs._+_ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ❌)) (sym (vampagda-f100 x0))) (sym (vampagda-f944 (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) x0))) (cong (λ ❌ → ❌) (vampagda-f100 x0)))
  vampagda-f2549 : ∀ (x0 : complex.defs.ℝ) (x1 : complex.defs.ℝ) → (complex.defs.-_ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))) ≡ (complex.defs._+_ (complex.defs._*_ x0 x1) (complex.defs.-_ (complex.defs._*_ x0 x1)))
  vampagda-f2549 x0 x1 = (trans (vampagda-f1909 (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) (complex.defs._*_ x0 x1)) (cong (λ ❌ → (complex.defs._+_ (complex.defs._*_ x0 x1) (complex.defs.-_ ❌))) (sym (vampagda-f944 x1 x0))))
  vampagda-f2553 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs.-_ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)))
  vampagda-f2553 x0 = (trans (vampagda-f76 (complex.defs._*_ x0 x0)) (sym (vampagda-f2549 x0 x0)))
  vampagda-f2564 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))) ≡ x0
  vampagda-f2564 x0 = (trans (sym (vampagda-f49 x0 (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)))) (vampagda-f2529 x0))
  vampagda-f2589 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0)) ≡ x0
  vampagda-f2589 x0 = (trans (cong (λ ❌ → (complex.defs._+_ x0 ❌)) (sym (vampagda-f50 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0))) (vampagda-f2564 x0))
  vampagda-f2701 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ x0 (complex.defs.-_ x0)) ≡ (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0))
  vampagda-f2701 x0 = (trans (cong (λ ❌ → (complex.defs._+_ x0 (complex.defs.-_ ❌))) (sym (vampagda-f2589 x0))) (sym (vampagda-f2065 x0 (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0))))
  vampagda-f2710 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0))
  vampagda-f2710 x0 = (trans (vampagda-f76 x0) (vampagda-f2701 x0))
  vampagda-f2724 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f2724 l0 = (vampagda-f80 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.re x) ❌) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (vampagda-f2710 (complex.defs.im x)))))
  vampagda-f2738 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f2738 l0 = (vampagda-f2724 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f49 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))))
  vampagda-f2744 : x ≡ (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f2744 l0 = (vampagda-f2738 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs._+_ (complex.defs.im x) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x))))) (sym (vampagda-f53 (complex.defs.re x))))))
  vampagda-f2756 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.-_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero)) ≡ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f2756 x0 = (trans (cong (λ ❌ → (complex.defs.-_ ❌)) (vampagda-f2553 x0)) (vampagda-f779 (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))))
  vampagda-f2761 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._*_ x0 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))
  vampagda-f2761 x0 = (trans vampagda-f104 (vampagda-f2756 x0))
  vampagda-f3063 : ∀ (x0 : complex.defs.ℝ) → (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) ≡ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0)
  vampagda-f3063 x0 = (trans (vampagda-f2761 x0) (vampagda-f50 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0))
  vampagda-f3097 : x ≡ (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs._+_ (complex.defs.im x) (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f3097 l0 = (vampagda-f2744 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs._+_ (complex.defs.im x) ❌))) (vampagda-f3063 (complex.defs.re x)))))
  vampagda-f3107 : x ≡ (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f3107 l0 = (vampagda-f3097 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs.re x) ❌)) (sym (vampagda-f49 (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))))))
  vampagda-f3112 : x ≡ (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs.im x)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f3112 l0 = (vampagda-f3107 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs.re x) ❌)) (sym (vampagda-f53 (complex.defs.im x))))))
  vampagda-f3115 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.re x)) (complex.defs.-_ (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x)))) (complex.defs._+_ (complex.defs._*_ (complex.defs.fromℕ (Agda.Builtin.Nat.Nat.suc Agda.Builtin.Nat.Nat.zero)) (complex.defs.im x)) (complex.defs._*_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)))) ≡ x
  vampagda-f3115 = (vampagda-f3112 (sym (vampagda-f68 x)))

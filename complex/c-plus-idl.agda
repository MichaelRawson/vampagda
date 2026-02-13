module complex.c-plus-idl where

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


+ᶜ-idl : LeftIdentity 𝟘ᶜ _+ᶜ_

private
  vamp-goal : String
  vamp-goal = print-prog (props ++ [ kgoal +ᶜ-idl ])

+ᶜ-idl x = vampagda-f76 where
  open import Agda.Builtin.Nat
  vampagda-f14 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0) ≡ x0
  vampagda-f14 x0 = (complex.defs.+ʳ-idl x0)
  vampagda-f29 : ∀ (x0 : complex.defs.ℂ) → x0 ≡ (complex.defs.ℂ._+_i (complex.defs.re x0) (complex.defs.im x0))
  vampagda-f29 x0 = (complex.defs.complex-eta x0)
  vampagda-f33 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f33 l0 = l0
  vampagda-f37 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f37 l0 = (vampagda-f33 (sym l0))
  vampagda-f52 : ∀ (x0 : complex.defs.ℝ) → (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) x0) ≡ x0
  vampagda-f52 x0 = (vampagda-f14 x0)
  vampagda-f67 : ∀ (x0 : complex.defs.ℂ) → (complex.defs.ℂ._+_i (complex.defs.re x0) (complex.defs.im x0)) ≡ x0
  vampagda-f67 x0 = (sym (vampagda-f29 x0))
  vampagda-f70 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f70 l0 = (vampagda-f37 l0)
  vampagda-f73 : x ≡ (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs.im x)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f73 l0 = (vampagda-f70 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) ❌)) (sym (vampagda-f52 (complex.defs.im x))))))
  vampagda-f74 : x ≡ (complex.defs.ℂ._+_i (complex.defs.re x) (complex.defs.im x)) → (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f74 l0 = (vampagda-f73 (trans l0 (cong (λ ❌ → (complex.defs.ℂ._+_i ❌ (complex.defs.im x))) (sym (vampagda-f52 (complex.defs.re x))))))
  vampagda-f76 : (complex.defs.ℂ._+_i (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.re x)) (complex.defs._+_ (complex.defs.fromℕ Agda.Builtin.Nat.Nat.zero) (complex.defs.im x))) ≡ x
  vampagda-f76 = (vampagda-f74 (sym (vampagda-f67 x)))

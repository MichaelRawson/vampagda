{-# OPTIONS --allow-exec #-}
-- A step that isinglass cannot translate: Vampire proves f x ≡ c by a case
-- split on x, from its exhaustiveness axiom for ℕ (every n is zero or the
-- suc of its predecessor), which isinglass cannot use yet.  by-vampire asks
-- isinglass for a complete proof (--complete), so it stops with the rule,
-- rather than leave a hole in the proof.
-- expect-error: the proof would have holes
module FailHoles where

open import Relation.Binary.PropositionalEquality
open import Data.Nat using (ℕ; zero; suc)
open import Vampire

postulate
  f : ℕ → ℕ
  c : ℕ
  f-zero : f zero ≡ c
  f-suc : ∀ n → f (suc n) ≡ c

f-const : ∀ x → f x ≡ c
f-const = by-vampire (f-zero ∷ f-suc ∷ [])

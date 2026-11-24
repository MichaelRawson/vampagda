{-# OPTIONS --allow-exec #-}
-- Function clauses: the clauses of the functions in a problem are hints
-- too, proved by refl, as Vampire can build new instances of their left
-- sides that normalisation could not see: here suc y + z, once f y is
-- rewritten to suc y.
module Clauses where

open import Relation.Binary.PropositionalEquality
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Vampire

postulate
  f : ℕ → ℕ
  f-suc : ∀ x → f x ≡ suc x

-- suc n + m ≡ suc (n + m)
plus : ∀ y z → f y + z ≡ suc (y + z)
plus = by-vampire (f-suc ∷ [])

-- suc n * m ≡ m + n * m, and the clauses of _+_, which those of _*_ mention
times : ∀ y z → f y * z ≡ z + y * z
times = by-vampire (f-suc ∷ [])

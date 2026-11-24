{-# OPTIONS --allow-exec #-}
-- A module parameter that only becomes part of a symbol: in X.h 3 V x the
-- argument 3 is not forced by the type of X.h, but it comes before V,
-- which is, so the symbol is X.h 3 V applied to x.
module Phantom where

open import Relation.Binary.PropositionalEquality
open import Data.Nat using (ℕ)
open import Vampire

module X (A : ℕ) (B : Set) where
  postulate
    h : B → B
    hh : ∀ x → h (h x) ≡ x

module _ (V : Set) where
  open X 3 V

  h4 : ∀ x → h (h (h (h x))) ≡ x
  h4 = by-vampire (hh ∷ [])

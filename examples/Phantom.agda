{-# OPTIONS --allow-exec #-}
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

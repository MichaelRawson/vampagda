{-# OPTIONS --allow-exec #-}
-- Dependent sorts are outside the fragment: the sort Vec V n mentions
-- the bound n, so the macro stops with an error before calling Vampire.
-- expect-error: depends on a variable bound in the formula
module FailDep where

open import Relation.Binary.PropositionalEquality
open import Function using (_∘_)
open import Data.Nat using (ℕ)
open import Data.Vec using (Vec; map)
open import Data.Vec.Properties using (map-∘)
open import Vampire

module _ (V : Set) (f g : V → V) where
  map-map : ∀ n (xs : Vec V n) → map f (map g xs) ≡ map (f ∘ g) xs
  map-map = by-vampire (fusion ∷ [])
    where
    fusion : ∀ n (xs : Vec V n) → map (f ∘ g) xs ≡ map f (map g xs)
    fusion n = map-∘ f g

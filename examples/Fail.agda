{-# OPTIONS --allow-exec #-}
module Fail where
open import Relation.Binary.PropositionalEquality
open import Vampire
open import Example using (V; ze; _+_; neutl; negl; assoc)

-- not a theorem of groups
comm : ∀ x y → x + y ≡ y + x
comm = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

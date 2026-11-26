{-# OPTIONS --allow-exec #-}
-- Not a theorem of groups: Vampire finds no proof.
-- expect-error: Vampire found no proof
module Fail where

open import Relation.Binary.PropositionalEquality
open import Vampire

postulate
  V     : Set
  ze    : V
  _+_   : V → V → V
  -_    : V → V
  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl  : ∀ u → (- u) + u ≡ ze

comm : ∀ x y → x + y ≡ y + x
comm = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

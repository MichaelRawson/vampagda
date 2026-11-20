{-# OPTIONS --allow-exec #-}
-- Group lemmas with longer proofs, from the left axioms only.
module Harder where

open import Relation.Binary.PropositionalEquality
open import Vampire

infixl 6 _+_
postulate
  V : Set
  ze : V
  _+_ : V → V → V
  -_ : V → V
  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl : ∀ u → (- u) + u ≡ ze

negr : ∀ x → x + (- x) ≡ ze
negr = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

neutr : ∀ x → x + ze ≡ x
neutr = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

neg-ze : - ze ≡ ze
neg-ze = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

cancel-l : ∀ x y z → x + y ≡ x + z → y ≡ z
cancel-l = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

neg-plus : ∀ x y → - (x + y) ≡ (- y) + (- x)
neg-plus = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

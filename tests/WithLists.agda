{-# OPTIONS --allow-exec #-}
-- The constructors of List in scope next to those of Hints: the hints
-- (neutl ∷ comm ∷ []) are still read as Hints, as the macro takes that
-- type, and xs as a List.
module WithLists where

open import Relation.Binary.PropositionalEquality
open import Data.List using (List; []; _∷_)
open import Vampire

postulate
  V : Set
  ze : V
  _+_ : V → V → V
  neutl : ∀ u → ze + u ≡ u
  comm : ∀ u v → u + v ≡ v + u

xs : List V
xs = ze ∷ []

neutr : ∀ u → u + ze ≡ u
neutr = by-vampire (neutl ∷ comm ∷ [])

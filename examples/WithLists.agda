{-# OPTIONS --allow-exec #-}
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

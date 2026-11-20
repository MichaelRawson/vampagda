{-# OPTIONS --allow-exec #-}
module CustomConfig where

open import Relation.Binary.PropositionalEquality
open import Data.Bool using (false)
open import Vampire

postulate
  V : Set
  ze : V
  _+_ : V → V → V
  -_ : V → V
  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl : ∀ u → (- u) + u ≡ ze

-- a longer time limit
cfg : Config
cfg = record default-config { vampire-args = "-t" ∷ "30" ∷ [] }

neg-neg : ∀ x → - (- x) ≡ x
neg-neg = by-vampire-with cfg (neutl ∷ negl ∷ assoc ∷ [])

-- isinglass's proof as it is, without its optimisations
neutr : ∀ x → x + ze ≡ x
neutr = by-vampire-with (record default-config { optimise = false }) (neutl ∷ negl ∷ assoc ∷ [])

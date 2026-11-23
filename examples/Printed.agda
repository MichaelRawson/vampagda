{-# OPTIONS --allow-exec #-}
-- Keeping a proof: print-vampire-proof proves the goal, writes the proof
-- to a module of its own, VampireProofs.Printed.ze-uniq (under the
-- directory Agda runs in), and fails with the text to replace the call by.
-- Kept.agda is this file after the replacement.
module Printed where

open import Relation.Binary.PropositionalEquality
open import Vampire
open import Example using (V; ze; _+_; -_; neutl; negl; assoc)

-- expect-error: The proof is written to
ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = print-vampire-proof "ze-uniq" (neutl ∷ negl ∷ assoc ∷ [])

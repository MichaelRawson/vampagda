-- Printed.agda after replacing print-vampire-proof by the text it gave:
-- the proof is in VampireProofs.Printed.ze-uniq, which Printed.agda
-- wrote, and is applied to the terms of the problem.  Neither the provers
-- nor --allow-exec are needed any more, nor Vampire.
module Kept where

open import Relation.Binary.PropositionalEquality
open import Example using (V; ze; _+_; -_; neutl; negl; assoc)

ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = λ zk0 zk1 zh0 → M.proof V _+_ -_ ze neutl negl assoc zk0 zk1 zh0
  where import VampireProofs.Printed.ze-uniq as M

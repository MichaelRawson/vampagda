open import Data.Product

postulate
  iota : Set
  p q r s : iota → Set
  t : Set
  c d : iota
  pqrs : ∀ x y → p x → q x → r y → s y
  st : s d → t
  pc : p c
  qc : q c
  rd : r d

goal = t

{-
sp1 | sp2
sp1 -> false
sp2 -> false
----
false
-}

{-
nsp1 -> sp2
(nsp1 -> goal) -> goal
sp2 -> goal
---
goal
-}

nsp1 : Set
nsp1 = ∃ (λ x → p x × q x)

sp1 : Set
sp1 = nsp1 → goal

sp2 : Set
sp2 = ∀ y → r y → s y

split : nsp1 → sp2
split (x , (px , qx)) y ry = pqrs x y px qx ry

comp1 : sp1 → ∀ x → p x → q x → goal
comp1 psp1 x px qx = psp1 (x , (px , qx))

comp2 : sp2 → ∀ y → r y → s y
comp2 psp2 = psp2

contr1 : sp1 → goal
contr1 psp1 = comp1 psp1 c pc qc

contr2 : sp2 → goal
contr2 psp2 = st (comp2 psp2 d rd)

final : goal
final = contr1 (λ z → contr2 (split z))

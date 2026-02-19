open import Relation.Binary.PropositionalEquality hiding ([_])

postulate
  V : Set
  ze : V
  _+_ : V → V → V
  -_ : V → V
  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl : ∀ u → (- u) + u ≡ ze


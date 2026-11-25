{-# OPTIONS --allow-exec #-}
-- Predicates: a type P t₁ … tₙ of a predicate P : A₁ → … → Aₙ → Set is an
-- atom, which Vampire gets as a function into Bool.  An atom may be a
-- hypothesis of a hint or of the goal, or the conclusion: here a law of
-- inverses that holds only for what is not zero, guarded by NonZero.
module Predicates where

open import Relation.Binary.PropositionalEquality
open import Vampire

infixl 7 _*_
postulate
  V : Set
  one : V
  _*_ : V → V → V
  inv : V → V
  NonZero : V → Set

  *-assoc : ∀ x y z → (x * y) * z ≡ x * (y * z)
  *-idl : ∀ x → one * x ≡ x
  *-linv : ∀ x → NonZero x → inv x * x ≡ one
  nz-* : ∀ x y → NonZero x → NonZero y → NonZero (x * y)

-- atoms as hypotheses and as the conclusion
nz-sq : ∀ x → NonZero x → NonZero (x * x)
nz-sq = by-vampire (nz-* ∷ [])

-- a guarded law, used under the goal's hypothesis
cancel : ∀ x y → NonZero x → inv x * (x * y) ≡ y
cancel = by-vampire (*-assoc ∷ *-idl ∷ *-linv ∷ [])

-- a predicate holds of what is equal
nz-idl : ∀ x → NonZero x → NonZero (one * x)
nz-idl = by-vampire (*-idl ∷ [])

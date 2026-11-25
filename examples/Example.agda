{-# OPTIONS --allow-exec #-}
module Example where

-- isinglass's proofs use _≡_, sym, trans and cong: they must be in scope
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

-- the neutral element is unique
ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

-- left inverses are right inverses
inv-unique : ∀ x y → x + y ≡ ze → x ≡ - y
inv-unique = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

-- negation is an involution
neg-neg : ∀ x → - (- x) ≡ x
neg-neg = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

-- a group in which every element is its own inverse is commutative
module Squares where
  postulate
    X : Set
    mul : X → X → X
    eps : X

    assoc′ : ∀ x y z → mul (mul x y) z ≡ mul x (mul y z)
    idl : ∀ x → mul eps x ≡ x
    sq : ∀ x → mul x x ≡ eps

  comm : ∀ x y → mul x y ≡ mul y x
  comm = by-vampire (assoc′ ∷ idl ∷ sq ∷ [])

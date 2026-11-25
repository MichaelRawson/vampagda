{-# OPTIONS --allow-exec #-}
-- The arithmetic combinators are complete: from Plus, Mult, Pow and Zero
-- (the types of Church numerals' addition, multiplication, exponentiation
-- and zero) and application, K, C and S follow, all by Vampire.  A theorem
-- a is Tm a, a predicate, so that a proof is a combinator term:
-- normalising one (C-c C-n S) shows the term that Vampire found, which the
-- DISPLAY forms print without its type arguments, e.g.
--
--   λ … → Mult′ $′ (Mult′ $′ (Plus′ $′ Pow′) $′ Mult′) $′ (Mult′ $′ Pow′)
--
-- (casc mode does not always find the same proof).
module Combinators where

open import Relation.Binary.PropositionalEquality
open import Vampire

infixr 5 _⇒_
postulate
  TY : Set
  _⇒_ : TY → TY → TY
  Tm : TY → Set

  _$_ : ∀ a b → Tm (a ⇒ b) → Tm a → Tm b
  Plus : ∀ a b s z → Tm ((s ⇒ z ⇒ a) ⇒ (s ⇒ a ⇒ b) ⇒ s ⇒ z ⇒ b)
  Mult : ∀ a b s → Tm ((s ⇒ a) ⇒ (a ⇒ b) ⇒ s ⇒ b)
  Pow : ∀ a b → Tm (a ⇒ (a ⇒ b) ⇒ b)
  Zero : ∀ a b → Tm (a ⇒ b ⇒ b)

-- the same, with their types implicit: the DISPLAY forms of the
-- combinators, and terms that check as they are printed
infixl 10 _$′_
_$′_ : ∀ {a b} → Tm (a ⇒ b) → Tm a → Tm b
_$′_ = _$_ _ _

Plus′ : ∀ {a b s z} → Tm ((s ⇒ z ⇒ a) ⇒ (s ⇒ a ⇒ b) ⇒ s ⇒ z ⇒ b)
Plus′ = Plus _ _ _ _

Mult′ : ∀ {a b s} → Tm ((s ⇒ a) ⇒ (a ⇒ b) ⇒ s ⇒ b)
Mult′ = Mult _ _ _

Pow′ : ∀ {a b} → Tm (a ⇒ (a ⇒ b) ⇒ b)
Pow′ = Pow _ _

Zero′ : ∀ {a b} → Tm (a ⇒ b ⇒ b)
Zero′ = Zero _ _

{-# DISPLAY _$_ _ _ f x = f $′ x #-}
{-# DISPLAY Plus _ _ _ _ = Plus′ #-}
{-# DISPLAY Mult _ _ _ = Mult′ #-}
{-# DISPLAY Pow _ _ = Pow′ #-}
{-# DISPLAY Zero _ _ = Zero′ #-}

-- Vampire in casc mode, on all cores
casc : Config
casc = record default-config { vampire-args = "--mode" ∷ "casc" ∷ "--cores" ∷ "0" ∷ "-t" ∷ "300" ∷ [] }

combinators : Hints
combinators = _$_ ∷ Plus ∷ Mult ∷ Pow ∷ Zero ∷ []

-- by hand, K = Mult′ $′ Pow′ $′ (Mult′ $′ Zero′)
K : ∀ a b → Tm (a ⇒ b ⇒ a)
K = by-vampire-with casc combinators

-- by hand, C = Mult′ $′ Mult′ $′ (Mult′ $′ Pow′)
C : ∀ a b c → Tm ((a ⇒ b ⇒ c) ⇒ b ⇒ a ⇒ c)
C = by-vampire-with casc combinators

S : ∀ a b c → Tm ((a ⇒ b ⇒ c) ⇒ (a ⇒ b) ⇒ (a ⇒ c))
S = by-vampire-with casc combinators

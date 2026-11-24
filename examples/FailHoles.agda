{-# OPTIONS --allow-exec #-}
-- A step that isinglass cannot translate: Vampire refutes suc x ≡ zero by
-- the distinctness of constructors, for which isinglass has no lemma yet.
-- by-vampire asks isinglass for a complete proof (--complete), so it stops
-- with the rule, rather than leave a hole in the proof.
-- expect-error: the proof would have holes, for term_algebras_distinctness
module FailHoles where

open import Relation.Binary.PropositionalEquality
open import Data.Nat using (ℕ; zero; suc)
open import Vampire

dist : ∀ x y → suc x ≡ zero → x ≡ y
dist = by-vampire []

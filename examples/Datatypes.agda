{-# OPTIONS --allow-exec #-}
-- Datatypes: a sort that is a datatype is declared to Vampire as one, so
-- that it knows its constructors, and literals of ℕ are suc (… zero).
-- Vampire's injectivity and distinctness of constructors are translated by
-- lemmas that the proof takes, made with the problem.
module Datatypes where

open import Relation.Binary.PropositionalEquality
open import Data.Nat using (ℕ; zero; suc)
open import Vampire

postulate
  f : ℕ → ℕ

-- injectivity of suc
suc-inj : ∀ x y → suc x ≡ suc y → x ≡ y
suc-inj = by-vampire []

-- constructors on both sides of the goal: congruence
suc-cong : ∀ x y → f x ≡ y → suc (suc (f x)) ≡ suc (suc y)
suc-cong = by-vampire []

-- distinct constructors: suc x ≡ zero is impossible
suc-zero : ∀ x y → suc x ≡ zero → x ≡ y
suc-zero = by-vampire []

-- a literal, and injectivity twice
three : ∀ x y → f x ≡ 3 → f x ≡ suc y → y ≡ 2
three = by-vampire []

-- a datatype of our own, with a constructor of three arguments
data Tree : Set where
  leaf : Tree
  node : Tree → ℕ → Tree → Tree

node-inj : ∀ l r m n → node l m r ≡ node l n r → m ≡ n
node-inj = by-vampire []

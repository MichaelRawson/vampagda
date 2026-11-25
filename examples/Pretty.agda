{-# OPTIONS --allow-exec --rewriting #-}
-- Reading a proof of by-vampire: normalising it (C-c C-n) inlines its
-- steps, and shows it as a term of trans, sym and cong over the hints.
-- Rewrite rules on proofs of _≡_ simplify that term, and DISPLAY prints
-- trans as an operator, so that the proof reads as one chain of steps;
-- they change neither the proof that Agda checks nor its type.  The rules
-- must be active where the proof is found: those of Example, normalised
-- here, are left as they were.  Try
--
--   C-c C-n ze-uniq        a chain  sym (neutl u) ⊡ … ⊡ neutl …
--   C-c C-n comm
module Pretty where

open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; trans-reflʳ; sym-cong; cong-id; trans-assoc)
open import Vampire
open import Example using (V; ze; _+_; -_; assoc; neutl; negl; module Squares)
open Squares using (X; mul; eps; assoc′; idl; sq)

infixr 5 _⊡_
_⊡_ = trans
{-# DISPLAY trans = _⊡_ #-}

{-# BUILTIN REWRITE _≡_ #-}

-- the rules the standard library lacks
module _ {X : Set} where
  sym-sym : ∀ {x y : X} {p : x ≡ y} → sym (sym p) ≡ p
  sym-sym {p = refl} = refl

  sym-trans : ∀ {x y z : X} {p : x ≡ y} {q : y ≡ z} → sym (trans p q) ≡ trans (sym q) (sym p)
  sym-trans {p = refl} {q = refl} = refl

{-# REWRITE sym-sym sym-trans trans-reflʳ sym-cong cong-id trans-assoc #-}

-- as in Example
ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

comm : ∀ x y → mul x y ≡ mul y x
comm = by-vampire (assoc′ ∷ idl ∷ sq ∷ [])

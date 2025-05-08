module _ where

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning

-- Inductive version of the theorem and its proof.
module Inductive where

  data Nat : Set where
    z : Nat
    s : Nat → Nat

  plus : Nat → Nat → Nat
  plus z b = b
  plus (s a) b = s (plus a b)

  thm : ∀ a b → plus a (s b) ≡ s (plus a b)
  thm z b = refl
  thm (s a) b = cong s (thm a b)

  -- Now we can envision translation from Vampire
  -- using some helpers.

  plus-z : ∀ a → plus z a ≡ a
  plus-z a = refl

  plus-s : ∀ a b → plus (s a) b ≡ s (plus a b)
  plus-s a b = refl

  thm-v : ∀ a b → plus a (s b) ≡ s (plus a b)
  thm-v z b = 
    begin
      plus z (s b)      ≡⟨ plus-z (s b) ⟩
      s b               ≡⟨ cong s (sym (plus-z b)) ⟩
      s (plus z b)
    ∎
  thm-v (s a) b = 
    begin
      plus (s a) (s b)  ≡⟨ plus-s a (s b) ⟩
      s (plus a (s b))  ≡⟨ cong s (thm-v a b) ⟩
      s (s (plus a b))  ≡⟨ cong s (sym (plus-s a b)) ⟩
      s (plus (s a) b)
    ∎

-- Definition using nat theory
module Theory where

  record T : Set₁ where
    field
      Nat : Set
      z : Nat
      s : Nat → Nat

      plus : Nat → Nat → Nat
      plus-z : ∀ a → plus z a ≡ a
      plus-s : ∀ a b → plus (s a) b ≡ s (plus a b)

      comm : ∀ a b → plus a b ≡ plus b a
      -- assoc : ∀ a b c → plus a (plus b c) ≡ plus (plus a b) c


  -- Assume that we have a model of this theory called N
  module _ (N : T) where
    -- get access to all the operatons/equalities of N
    open T N  
  
    thm-v : ∀ a b → plus a (s b) ≡ s (plus a b)
    thm-v a b =
      begin
        plus a (s b)  ≡⟨ comm a (s b) ⟩
        plus (s b) a  ≡⟨ plus-s b a ⟩
        s (plus b a)  ≡⟨ cong s (comm b a) ⟩
        s (plus a b)
      ∎

    
      
-- Definition using nat theory
module Theory2 where

  open import Data.Sum
  open import Data.Product

  record T : Set₁ where
    field
      Nat : Set
      z : Nat
      s : Nat → Nat

      ind : (P : Nat → Set) → P z → (∀ n → P n → P (s n)) → ∀ n → P n

      plus : Nat → Nat → Nat
      plus-z : ∀ a → plus z a ≡ a
      plus-s : ∀ a b → plus (s a) b ≡ s (plus a b)

  -- Assume that we have a model of this theory called N
  module _ (N : T) where
    -- get access to all the operatons/equalities of N
    open T N  
  
    thm-v : ∀ a b → plus a (s b) ≡ s (plus a b)
    thm-v = 
      ind _
          (λ b →
           begin
             plus z (s b) ≡⟨ plus-z (s b) ⟩
             s b          ≡⟨ cong s (sym (plus-z b)) ⟩
             s (plus z b)
           ∎)
          (λ a-1 IH b →
           begin
             plus (s a-1) (s b) ≡⟨ plus-s a-1 (s b) ⟩
             s (plus a-1 (s b)) ≡⟨ cong s (IH b) ⟩
             s (s (plus a-1 b)) ≡⟨ cong s (sym (plus-s a-1 b)) ⟩
             s (plus (s a-1) b)
           ∎)

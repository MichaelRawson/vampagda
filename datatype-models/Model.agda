open import Data.Nat
open import Data.Nat.Properties
open import Data.Fin as F using (Fin; zero; suc)
open import Data.Empty
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary
open import Function

module _ where

-- Theory of Nat including constructors, induction and some axioms
record NatLang : Set₁ where
  infixr 5 _⊡_
  field
    -- Carrier
    N : Set

    -- Constructors
    z : N
    s : N → N

    -- Equality of natural numbers
    Eq : N → N → Set

    -- Properties of equalities
    `refl : ∀ {x} → Eq x x
    `sym : ∀ {x y} → Eq x y → Eq y x
    _⊡_ : ∀ {x y z} → Eq x y → Eq y z → Eq x z
    `cong : ∀ {x y} (f : N → N) → Eq x y → Eq (f x) (f y)

    -- Induction Pricniple
    Ind : (P : N → Set) → P z → (∀ n → P n → P (s n)) → ∀ n → P n

    -- Axioms
    -- For now these are function definitions, but
    -- this can be any definition and equality.
    plus : N → N → N
    `plus-1 : ∀ {n} → Eq (plus z n) n 
    `plus-2 : ∀ {m n} → Eq (plus (s m) n) (s (plus m n))

    --`+-idl : ∀ {n} → Eq (plus n z) n

-- Initial model for our theory.
-- If we can deifine this, then we can use the above language
-- to construct proofs.
module I where
  open NatLang

  ℕ-elim : (P : ℕ → Set) → P 0 → (∀ m → P m → P (suc m)) → ∀ n → P n
  ℕ-elim P z s zero = z
  ℕ-elim P z s (suc n) = s n (ℕ-elim P z s n)

  Initial : NatLang
  Initial .N = ℕ
  Initial .z = zero
  Initial .s = suc
  Initial .plus = _+_
  Initial .Eq = _≡_
  Initial .`refl = refl
  Initial .`sym = sym
  Initial ._⊡_ = trans
  Initial .`cong f p = cong f p
  Initial .Ind = ℕ-elim
  Initial .`plus-1 = refl
  Initial .`plus-2 = refl
  --Initial .`+-idl {n} = +-identityʳ n

{-
module Proof (NL : NatLang) where
  open NatLang NL

  plus-z-z : (n : N) → Eq (plus (plus n z) z) n
  plus-z-z n = ? -- `trans `+-idl `+-idl

ex = let open Proof I.Initial in plus-z-z
-}

-- Example of a few inductive proofs.
module IndProof (NL : NatLang) where

  open NatLang NL

  plus-z : ∀ n → Eq (plus n z) n
  plus-z = Ind (λ n → Eq (plus n z) n) `plus-1 λ n ih → (`plus-2 ⊡ `cong s ih)

  plus-assoc : ∀ x y z → Eq (plus (plus x y) z) (plus x (plus y z))
  plus-assoc = Ind _ (λ y z → `cong (λ x → plus x z) `plus-1 ⊡ `sym `plus-1)
                     (λ n ih y zz → `cong (λ x → plus x zz) `plus-2 ⊡ `plus-2 ⊡ `sym (`plus-2 ⊡ `cong s (`sym (ih y zz))))
  
-- sanity check
ind-ex : (x y z : ℕ) → x + y + z ≡ x + (y + z)
ind-ex = let open IndProof I.Initial in plus-assoc




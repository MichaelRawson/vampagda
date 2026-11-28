{-# OPTIONS --allow-exec #-}
-- The running example: the complex numbers, as a structure with its laws
-- (Complex), built over an axiomatised field of reals (Reals), with the
-- laws proved by Vampire.
module Complex where

open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
open import Vampire
import Algebra.Definitions as AD

-- the real numbers, as far as we need them
record Reals : Set₁ where
  infixl 6 _+_
  infixl 7 _*_
  infix 8 -_
  field
    ℝ : Set
    _+_ _*_ : ℝ → ℝ → ℝ
    -_ : ℝ → ℝ
    ι : ℕ → ℝ

  open AD {A = ℝ} _≡_
  field
    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity (ι 0) _+_
    +-inv : LeftInverse (ι 0) -_ _+_
    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity (ι 1) _*_
    *-distl : _*_ DistributesOverˡ _+_

    -- the naturals among the reals
    ι-inj : ∀ m n → ι m ≡ ι n → m ≡ n
    ι-+ : ∀ m n → ι (m ℕ.+ n) ≡ ι m + ι n
    ι-* : ∀ m n → ι (m ℕ.* n) ≡ ι m * ι n

    -- inv n is 1 / (1 + n)
    inv : ℕ → ℝ
    inv-mul : ∀ n → ι (suc n) * inv n ≡ ι 1

    π : ℝ
    sin cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡ cos x
    sin[2πn] : ∀ n → sin (ι 2 * π * ι n) ≡ ι 0
    cos[2πn] : ∀ n → cos (ι 2 * π * ι n) ≡ ι 1
    sin[x+y] : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y] : ∀ x y → cos (x + y) ≡ cos x * cos y + - (sin x * sin y)

-- Vampire in casc mode, on all cores
casc : Config
casc = record default-config { vampire-args = "--mode" ∷ "casc" ∷ "--cores" ∷ "0" ∷ "-t" ∷ "60" ∷ [] }

-- the complex numbers: their operations, roots of unity (-ωᶜ n k is
-- e^(-2πik/(1+n))), and laws
record Complex : Set₁ where
  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_
  field
    ℂ : Set
    𝟘ᶜ 𝟙ᶜ : ℂ
    _+ᶜ_ _*ᶜ_ : ℂ → ℂ → ℂ
    -ᶜ_ : ℂ → ℂ
    -ωᶜ : ℕ → ℕ → ℂ

  open AD {A = ℂ} _≡_
  field
    +ᶜ-assoc : Associative _+ᶜ_
    +ᶜ-comm : Commutative _+ᶜ_
    +ᶜ-idl : LeftIdentity 𝟘ᶜ _+ᶜ_
    +ᶜ-inv : LeftInverse 𝟘ᶜ -ᶜ_ _+ᶜ_
    *ᶜ-comm : Commutative _*ᶜ_
    *ᶜ-idl : LeftIdentity 𝟙ᶜ _*ᶜ_
    *ᶜ-distl : _*ᶜ_ DistributesOverˡ _+ᶜ_
    *ᶜ-assoc : Associative _*ᶜ_

    ωᶜ-x-0 : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
    ωᶜ-x-yx : ∀ x y → -ωᶜ x ((1 ℕ.+ x) ℕ.* y) ≡ 𝟙ᶜ
    ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ x ℕ.* y) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
    ωᶜ-x-y+z : ∀ x y z → -ωᶜ x (y ℕ.+ z) ≡ -ωᶜ x y *ᶜ -ωᶜ x z

module Construction (R : Reals) where
  open Reals R

  -- without η: Agda would contract re a + im a i to a, also in the type of
  -- ℂ-η below, and Vampire must be told of η as a hint.  A data type,
  --   data ℂ : Set where _+_i : ℝ → ℝ → ℂ
  -- with re and im by pattern matching, works too, but is slower: ℂ is
  -- then a datatype for Vampire, not an opaque sort, and in casc mode
  -- *ᶜ-assoc took 5.9 s rather than 0.05 s (Vampire master, November 2026).
  record ℂ : Set where
    no-eta-equality; pattern; constructor _+_i
    field re im : ℝ
  open ℂ

  ιᶜ : ℕ → ℂ
  ιᶜ n = ι n + ι 0 i

  𝟘ᶜ 𝟙ᶜ : ℂ
  𝟘ᶜ = ιᶜ 0
  𝟙ᶜ = ιᶜ 1

  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_

  -- The operations are defined through re and im.  By pattern matching,
  --   (a + b i) *ᶜ (c + d i) = (a * c + - (b * d)) + (a * d + b * c) i
  -- Vampire would need ℂ-η on every variable before using the clause, and
  -- *ᶜ-assoc timed out after 60 s (Vampire master, November 2026).
  _+ᶜ_ : ℂ → ℂ → ℂ
  a +ᶜ b = (re a + re b) + (im a + im b) i

  -ᶜ_ : ℂ → ℂ
  -ᶜ a = (- re a) + (- im a) i

  _*ᶜ_ : ℂ → ℂ → ℂ
  a *ᶜ b = (re a * re b + - (im a * im b)) + (re a * im b + im a * re b) i

  e^i_ : ℝ → ℂ
  e^i x = cos x + sin x i

  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- (ι 2 * π * ι k * inv n))

  -- a complex number is the pair of its parts
  ℂ-η : ∀ a → a ≡ re a + im a i
  ℂ-η (x + y i) = refl

  -- the laws of the reals, and η for ℂ
  laws : Hints
  laws = ℂ-η ∷ +-assoc ∷ +-comm ∷ +-idl ∷ +-inv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-distl ∷ []

  -- distributivity on the right: given to Vampire, it proves *ᶜ-assoc at
  -- once, rather than in about 20 s; it does not slow down the other laws
  *-distr : ∀ x y z → (y + z) * x ≡ y * x + z * x
  *-distr = by-vampire laws

  -- the hints for the laws of ℂ, and for those of roots of unity
  ℂ-laws : Hints
  ℂ-laws = *-distr ∷ laws

  ω-laws : Hints
  ω-laws = ι-inj ∷ ι-+ ∷ ι-* ∷ inv-mul
         ∷ sin[-x] ∷ cos[-x] ∷ sin[2πn] ∷ cos[2πn] ∷ sin[x+y] ∷ cos[x+y]
         ∷ ℕₚ.*-distribˡ-+ ∷ ℕₚ.+-comm ∷ ℕₚ.+-assoc ∷ ℕₚ.*-identityʳ ∷ ℂ-laws

  complex : Complex
  complex = record
    { ℂ = ℂ ; 𝟘ᶜ = 𝟘ᶜ ; 𝟙ᶜ = 𝟙ᶜ ; _+ᶜ_ = _+ᶜ_ ; _*ᶜ_ = _*ᶜ_ ; -ᶜ_ = -ᶜ_ ; -ωᶜ = -ωᶜ
    ; +ᶜ-assoc = by-vampire-with casc ℂ-laws
    ; +ᶜ-comm = by-vampire-with casc ℂ-laws
    ; +ᶜ-idl = by-vampire-with casc ℂ-laws
    ; +ᶜ-inv = by-vampire-with casc ℂ-laws
    ; *ᶜ-comm = by-vampire-with casc ℂ-laws
    ; *ᶜ-idl = by-vampire-with casc ℂ-laws
    ; *ᶜ-distl = by-vampire-with casc ℂ-laws
    ; *ᶜ-assoc = by-vampire-with casc ℂ-laws
    ; ωᶜ-x-0 = by-vampire-with casc ω-laws
    ; ωᶜ-x-yx = by-vampire-with casc ω-laws
    ; ωᶜ-xy-xk = by-vampire-with casc ω-laws
    ; ωᶜ-x-y+z = by-vampire-with casc ω-laws
    }

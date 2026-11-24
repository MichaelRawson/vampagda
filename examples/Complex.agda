{-# OPTIONS --allow-exec #-}
-- The running example: the complex numbers, as a structure with its laws
-- (Complex), built over an axiomatised field of reals (Reals), with the
-- laws proved by Vampire.
module Complex where

open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
open import Vampire

-- the real numbers, as far as we need them
record Reals : Set₁ where
  infixl 6 _+_
  infixl 7 _*_
  infix 8 -_
  field
    ℝ : Set
    _+_ _*_ : ℝ → ℝ → ℝ
    -_ : ℝ → ℝ
    fromℕ : ℕ → ℝ

    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm : ∀ x y → x + y ≡ y + x
    +-idl : ∀ x → fromℕ 0 + x ≡ x
    +-inv : ∀ x → (- x) + x ≡ fromℕ 0
    *-assoc : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm : ∀ x y → x * y ≡ y * x
    *-idl : ∀ x → fromℕ 1 * x ≡ x
    *-distl : ∀ x y z → x * (y + z) ≡ x * y + x * z

    -- the naturals among the reals
    fromℕ-inj : ∀ m n → fromℕ m ≡ fromℕ n → m ≡ n
    fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≡ fromℕ m + fromℕ n
    fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≡ fromℕ m * fromℕ n

    -- inv n is 1 / (1 + n)
    inv : ℕ → ℝ
    inv-mul : ∀ n → fromℕ (suc n) * inv n ≡ fromℕ 1

    π : ℝ
    sin cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡ cos x
    sin[2πn] : ∀ n → sin (fromℕ 2 * π * fromℕ n) ≡ fromℕ 0
    cos[2πn] : ∀ n → cos (fromℕ 2 * π * fromℕ n) ≡ fromℕ 1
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

    +ᶜ-assoc : ∀ a b c → (a +ᶜ b) +ᶜ c ≡ a +ᶜ (b +ᶜ c)
    +ᶜ-comm : ∀ a b → a +ᶜ b ≡ b +ᶜ a
    +ᶜ-idl : ∀ a → 𝟘ᶜ +ᶜ a ≡ a
    +ᶜ-inv : ∀ a → (-ᶜ a) +ᶜ a ≡ 𝟘ᶜ
    *ᶜ-comm : ∀ a b → a *ᶜ b ≡ b *ᶜ a
    *ᶜ-idl : ∀ a → 𝟙ᶜ *ᶜ a ≡ a
    *ᶜ-distl : ∀ a b c → a *ᶜ (b +ᶜ c) ≡ a *ᶜ b +ᶜ a *ᶜ c
    *ᶜ-assoc : ∀ a b c → (a *ᶜ b) *ᶜ c ≡ a *ᶜ (b *ᶜ c)

    ωᶜ-x-0 : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
    ωᶜ-x-yx : ∀ x y → -ωᶜ x ((1 ℕ.+ x) ℕ.* y) ≡ 𝟙ᶜ
    ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ x ℕ.* y) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
    ωᶜ-x-y+z : ∀ x y z → -ωᶜ x (y ℕ.+ z) ≡ -ωᶜ x y *ᶜ -ωᶜ x z

module Construction (R : Reals) where
  open Reals R

  -- without η: Agda would contract re a + im a i to a, also in the type of
  -- ℂ-η below, and Vampire must be told of η as a hint
  record ℂ : Set where
    no-eta-equality
    pattern
    constructor _+_i
    field re im : ℝ
  open ℂ

  𝟘ᶜ 𝟙ᶜ : ℂ
  𝟘ᶜ = fromℕ 0 + fromℕ 0 i
  𝟙ᶜ = fromℕ 1 + fromℕ 0 i

  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_

  _+ᶜ_ : ℂ → ℂ → ℂ
  a +ᶜ b = (re a + re b) + (im a + im b) i

  -ᶜ_ : ℂ → ℂ
  -ᶜ a = (- re a) + (- im a) i

  _*ᶜ_ : ℂ → ℂ → ℂ
  a *ᶜ b = (re a * re b + - (im a * im b)) + (re a * im b + im a * re b) i

  e^i_ : ℝ → ℂ
  e^i x = cos x + sin x i

  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- (fromℕ 2 * π * fromℕ k * inv n))

  -- a complex number is the pair of its parts
  ℂ-η : ∀ a → a ≡ re a + im a i
  ℂ-η (x + y i) = refl

  -- the laws of the reals
  laws : Hints
  laws = +-assoc ∷ +-comm ∷ +-idl ∷ +-inv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-distl ∷ []

  -- distributivity on the right: given to Vampire, it proves *ᶜ-assoc at
  -- once, rather than in about 20 s
  *-distr : ∀ x y z → (y + z) * x ≡ y * x + z * x
  *-distr = by-vampire laws

  ω-laws : Hints
  ω-laws = +-assoc ∷ +-comm ∷ +-idl ∷ +-inv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-distl ∷ *-distr
         ∷ fromℕ-inj ∷ fromℕ-+ ∷ fromℕ-* ∷ inv-mul
         ∷ sin[-x] ∷ cos[-x] ∷ sin[2πn] ∷ cos[2πn] ∷ sin[x+y] ∷ cos[x+y]
         ∷ ℕₚ.*-distribˡ-+ ∷ ℕₚ.+-comm ∷ ℕₚ.+-assoc ∷ ℕₚ.*-identityʳ ∷ []

  complex : Complex
  complex = record
    { ℂ = ℂ ; 𝟘ᶜ = 𝟘ᶜ ; 𝟙ᶜ = 𝟙ᶜ ; _+ᶜ_ = _+ᶜ_ ; _*ᶜ_ = _*ᶜ_ ; -ᶜ_ = -ᶜ_ ; -ωᶜ = -ωᶜ
    ; +ᶜ-assoc = by-vampire-with casc laws
    ; +ᶜ-comm = by-vampire-with casc laws
    ; +ᶜ-idl = by-vampire-with casc (ℂ-η ∷ laws)
    ; +ᶜ-inv = by-vampire-with casc laws
    ; *ᶜ-comm = by-vampire-with casc laws
    ; *ᶜ-idl = by-vampire-with casc (ℂ-η ∷ laws)
    ; *ᶜ-distl = by-vampire-with casc laws
    ; *ᶜ-assoc = by-vampire-with casc (*-distr ∷ laws)
    ; ωᶜ-x-0 = by-vampire-with casc ω-laws
    ; ωᶜ-x-yx = by-vampire-with casc ω-laws
    ; ωᶜ-xy-xk = by-vampire-with casc ω-laws
    ; ωᶜ-x-y+z = by-vampire-with casc ω-laws
    }

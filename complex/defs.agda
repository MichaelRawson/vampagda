module complex.defs  where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as ℕ
open import Data.List
open import Function
open import Extract
open import Smt

import Algebra.Structures as AlgebraStructures
import Algebra.Definitions as AlgebraDefinitions


-- Real numbers
postulate
  ℝ : Set
  π     : ℝ
  _+_   : ℝ → ℝ → ℝ
  _*_   : ℝ → ℝ → ℝ
  fromℕ : ℕ → ℝ
  -_    : ℝ → ℝ

  fromℕ-inj : ∀ x y → fromℕ x ≡ fromℕ y → x ≡ y
  fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≡ fromℕ m + fromℕ n
  fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≡ fromℕ m * fromℕ n

infixl 6 _-_
infixl 6 _+_
infixl 6 -_
infixl 10 _*_
infixl 10 _/_

_-_ : ℝ → ℝ → ℝ
a - b = a + (- b)
𝟘 = fromℕ 0
𝟙 = fromℕ 1

postulate
  -- 1 / (1 + x)
  inv : (x : ℕ) → ℝ
  --inv-mul : ∀ x → inv x * fromℕ (suc x) ≡ 𝟙
  inv-mul : ∀ x → fromℕ (suc x) * inv x  ≡ 𝟙

module RealDef = AlgebraDefinitions {A = ℝ} _≡_

postulate
  +ʳ-assoc : RealDef.Associative _+_
  +ʳ-comm : RealDef.Commutative _+_
  +ʳ-idl : RealDef.LeftIdentity 𝟘 _+_
  +ʳ-inv : RealDef.LeftInverse 𝟘 -_ _+_

  *ʳ-assoc : RealDef.Associative _*_
  *ʳ-comm  : RealDef.Commutative _*_
  *ʳ-idl   : RealDef.LeftIdentity 𝟙 _*_

  *ʳ-+-distl : _*_ RealDef.DistributesOverˡ _+_


_/_ : ℝ → ℕ → ℝ
a / n = a * inv n


postulate
    sin : ℝ → ℝ
    cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡   cos x
    sin[2πn] : ∀ n → sin (fromℕ 2 * π * fromℕ n) ≡ 𝟘
    cos[2πn] : ∀ n → cos (fromℕ 2 * π * fromℕ n) ≡ 𝟙
    sin[x+y] : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y] : ∀ x y → cos (x + y) ≡ cos x * cos y - sin x * sin y


-- Implementation of Complex numbers
data ℂ : Set where
  _+_i : (re im : ℝ) → ℂ

re : ℂ → ℝ
re (a + b i) = a
im : ℂ → ℝ
im (a + b i) = b


re-clause-1 : (a b : ℝ) → re (a + b i) ≡ a
re-clause-1 _ _ = refl 

im-clause-1 : (a b : ℝ) → im (a + b i) ≡ b
im-clause-1 _ _ = refl 

complex-eta : (c : ℂ) → c ≡ re c + im c i
complex-eta (a + b i) = refl


_+_-clause-1 : ∀ m → 0 ℕ.+ m ≡ m
_+_-clause-1 _ = refl
_+_-clause-2 : ∀ n m → (suc n) ℕ.+ m ≡ suc (n ℕ.+ m)
_+_-clause-2 _ _ = refl
_*_-clause-1 : ∀ m → 0 ℕ.* m ≡ 0
_*_-clause-1 _ = refl
_*_-clause-2 : ∀ n m → (suc n) ℕ.* m ≡ m ℕ.+ (n ℕ.* m)
_*_-clause-2 _ _ = refl

fromℕᶜ : ℕ → ℂ
fromℕᶜ n = fromℕ n + 𝟘 i 

𝟘ᶜ = fromℕᶜ 0
𝟙ᶜ = fromℕᶜ 1

_+ᶜ_ : ℂ → ℂ → ℂ
a +ᶜ b = (re a + re b) + (im a + im b) i

-ᶜ_ : ℂ → ℂ
-ᶜ a = (- re a) + (- im a) i

_*ᶜ_ : ℂ → ℂ → ℂ
a *ᶜ b = (re a * re b - im a * im b) + (re a * im b + im a * re b) i

e^i_ : ℝ → ℂ
e^i_ x = (cos x) + (sin x) i

-ωᶜ : ℕ → ℕ → ℂ
-ωᶜ n k = e^i (- fromℕ 2 * π * fromℕ k / n)



-- Basic properties that we need to prove most of
-- the properties.
props : List Smt
props = ([ kdata ℕ ]
         ++ kfun ℕ._+_
         ++ kfun ℕ._*_
         ++ [ kthm ℕ.*-distribˡ-+ ]
         ++ [ kthm ℕ.+-comm ]
         ++ [ kthm ℕ.+-assoc ]
         ++ [ kthm ℕ.*-identityʳ ]
         -- Real
         ++ [ kty ℝ ]
         ++ [ kfun-ty (-_) ] 
         ++ [ kfun-ty _+_ ] 
         ++ [ kfun-ty _*_ ]
         ++ [ kfun-ty fromℕ ] 
         ++ [ kfun-ty π ] 
         ++ [ kfun-ty inv ] 
         ++ [ kthm inv-mul ]
         ++ [ kthm +ʳ-comm ]
         ++ [ kthm *ʳ-comm ]
         ++ [ kthm +ʳ-assoc ]
         ++ [ kthm *ʳ-assoc ]
         ++ [ kthm +ʳ-idl ]
         ++ [ kthm *ʳ-idl ]
         ++ [ kthm +ʳ-inv ]
         ++ [ kthm *ʳ-+-distl ]

         ++ [ kthm fromℕ-inj ]
         ++ [ kthm fromℕ-+ ]
         ++ [ kthm fromℕ-* ]

         ++ [ kfun-ty sin ]
         ++ [ kfun-ty cos ]
         ++ [ kthm sin[-x] ]
         ++ [ kthm cos[-x] ]
         ++ [ kthm sin[2πn] ]
         ++ [ kthm cos[2πn] ]
         ++ [ kthm sin[x+y] ]
         ++ [ kthm cos[x+y] ]

         -- Complex
         ++ [ kty ℂ ]
         ++ [ kfun-ty _+_i ] 
         ++ kfun re 
         ++ kfun im
         ++ [ kthm complex-eta ]
         ++ kfun _+ᶜ_
         ++ kfun -ᶜ_
         ++ kfun _*ᶜ_
         ++ kfun -ωᶜ
         )

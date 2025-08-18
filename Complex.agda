open import Data.List
open import Data.String using (String)
open import Text.Printf
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)

import Algebra.Structures as AlgebraStructures
import Algebra.Definitions as AlgebraDefinitions

open import Extract
open import Smt

infixl 10 _⊡_
_⊡_ = trans

--{-# DISPLAY trans = _⊡_ #-}

rw : ∀ {A : Set} {l r : A} → l ≡ r → ∀ (C : A → Set) → C l → C r
rw refl _ cl = cl

record MaybeSym (A B : Set) : Set where
  field
    maybe_sym : A → B
open MaybeSym {{...}} public

instance
  YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
  YesSym = record {maybe_sym = sym}

  NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
  NoSym = record {maybe_sym = λ x → x}
  

{-
record Complex : Set₁ where
  infix  8 -_
  infixl 7 _*_
  infixl 6 _+_ _-_
  field
    ℂ : Set

    _+_ : ℂ → ℂ → ℂ
    _-_ : ℂ → ℂ → ℂ
    -_  : ℂ → ℂ
    _*_ : ℂ → ℂ → ℂ
    𝟘  : ℂ
    𝟙  : ℂ

    -- exp (i2πk / (1 + n))
    -ω : (N : ℕ) → (k : ℕ) → ℂ

  --open AlgebraStructures  {A = ℂ} _≡_
  open AlgebraDefinitions {A = ℂ} _≡_
  
  field

    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity 𝟘 _+_
    +-inv : LeftInverse 𝟘 -_ _+_

    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

    *-+-dist : _*_ DistributesOverˡ _+_
    --+-*-isCommutativeRing : IsCommutativeRing _+_ _*_ -_ 𝟘 𝟙


    ω-n-0  : ∀ {n}   → -ω n 0 ≡ 𝟙
    ω-n-mn : ∀ {n m} → -ω n (n ℕ.* m) ≡ 𝟙

    -- -ω xy xk = -ω x k | x ≢ 0, y ≢ 0
    -- => x = 1 + x′, y = 1 + y′
    -- -ω ((1 + x′)(1 + y′))   ((1 + x′)k) = -ω (1 + y′) k
    -- -ω (1 + x′ + y′ + x′y′) ((1 + x′)k) = -ω (1 + y′) k
    -- => -ω′ n k = -ω (1 + n) k 
    -- -ω′ (x′ + y′ + x′y′) ((1 + x′)k) = -ω′ y′ k
    ω-xy-xk : ∀ {x y k} → -ω (x ℕ.+ y ℕ.+ (x ℕ.* y)) k ≡ -ω y k 

    ω-n-x+y : ∀ {n x y} → -ω n (x ℕ.+ y) ≡ -ω n x * -ω n y

-}

--record Real : Set₁ where
--  field
  postulate
    ℝ : Set
    π     : ℝ
    _+_   : ℝ → ℝ → ℝ
    _*_   : ℝ → ℝ → ℝ
    fromℕ : ℕ → ℝ
    -_    : ℝ → ℝ


  infixl 6 _-_
  infixl 6 _+_
  infixl 6 -_
  infixl 10 _*_
  infixl 10 _/_

  _-_ : ℝ → ℝ → ℝ
  a - b = a + (- b)
  𝟘 = fromℕ 0
  𝟙 = fromℕ 1

  module _ where
    --open AlgebraStructures  {A = ℝ} _≡
    open AlgebraDefinitions {A = ℝ} _≡_
    --field
    postulate
      +-assoc : Associative _+_
      +-comm : Commutative _+_
      +-idl : LeftIdentity 𝟘 _+_
      +-inv : LeftInverse 𝟘 -_ _+_

      *-assoc : Associative _*_
      *-comm : Commutative _*_
      *-idl : LeftIdentity 𝟙 _*_

      *-+-dist : _*_ DistributesOverˡ _+_

      -- 1 / (1 + x)
      inv : (x : ℕ) → ℝ
      inv-mul : ∀ x → inv x * fromℕ (suc x) ≡ 𝟙

      sin : ℝ → ℝ
      cos : ℝ → ℝ

  _/_ : ℝ → ℕ → ℝ
  a / n = a * inv n


--module IComplex where --(r : Real) where
--module _ where --(r : Real) where
--postulate
--  r : Real

--open Real r --renaming  (𝟘 to 𝟘ᵣ)

data ℂ : Set where
  _+_i : (re im : ℝ) → ℂ

re : ℂ → ℝ
re (a + b i) = a
im : ℂ → ℝ
im (a + b i) = b

complex-eta : (c : ℂ) → c ≡ re c + im c i
complex-eta (a + b i) = refl

fromℕᶜ : ℕ → ℂ
fromℕᶜ n = fromℕ n + 𝟘 i 

𝟘ᶜ = fromℕᶜ 0
𝟙ᶜ = fromℕᶜ 1

_+ᶜ_ : ℂ → ℂ → ℂ
(a + b i) +ᶜ (c + d i) = (a + c) + (b + d) i

_*ᶜ_ : ℂ → ℂ → ℂ
(a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d - b * c) i

e^i_ : ℝ → ℂ
e^i_ x = (cos x) + (sin x) i

-ω : ℕ → ℕ → ℂ
-ω n k = e^i (- fromℕ 2 * π * fromℕ k / n)

open AlgebraStructures  {A = ℂ} _≡_
open AlgebraDefinitions {A = ℂ} _≡_

+ᶜ-assoc-pm : ∀ {rx} {ix} {ry} {iy} {rz} {iz} →
              ((rx + ry + rz) + (ix + iy + iz) i) ≡
              ((rx + (ry + rz)) + (ix + (iy + iz)) i)
+ᶜ-assoc-pm = ? 

+ᶜ-assoc : Associative _+ᶜ_
+ᶜ-assoc (rx + ix i) (ry + iy i) (rz + iz i) = ?


ex : String
ex = print-prog ([ kdata ℕ ]
                 ++ [ kfun-ty (-_) ] 
                 ++ [ kfun-ty _+_ ] 
                 ++ [ kfun-ty _*_ ]
                 ++ [ kfun-ty fromℕ ] 
                 ++ [ kthm +-comm ]
                 ++ [ kthm *-comm ]
                 ++ [ kthm +-assoc ]
                 ++ [ kthm *-assoc ]
                 ++ [ kthm +-idl ]
                 ++ [ kthm *-idl ]
                 ++ [ kthm +-inv ]
                 ++ [ kthm *-+-dist ]
                 -- Complex
                 ++ [ kdata ℂ ]
                 --++ [ kfun-ty re ] 
                 --++ [ kfun-ty im ] 
                 --++ [ kthm complex-eta ]
                 ++ kfun _+ᶜ_
                 ++ [ kgoal +ᶜ-assoc-pm ])

  
open import Reflection hiding (_>>=_;  pure; _>>_)
open import Reflection.AST.Term
open import Reflection.AST.Argument
open import Reflection.AST.DeBruijn
open import Reflection.TCM.Effectful
open import Reflection.TCM.Instances

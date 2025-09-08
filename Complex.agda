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

{-# DISPLAY trans = _⊡_ #-}

rw : ∀ {X Y : Set} (F G : X → Y) {l r : X} → F l ≡ G l → l ≡ r → F r ≡ G r
rw F G p q = trans (cong F (sym q)) (trans p (cong G q))

record MaybeSym (A B : Set) : Set where
  field
    maybe_sym : A → B
open MaybeSym {{...}} public

  
postulate
  ℝ : Set
  π     : ℝ
  _+_   : ℝ → ℝ → ℝ
  _*_   : ℝ → ℝ → ℝ
  fromℕ : ℕ → ℝ
  -_    : ℝ → ℝ


  sin : ℝ → ℝ
  cos : ℝ → ℝ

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
  inv-mul : ∀ x → inv x * fromℕ (suc x) ≡ 𝟙

module RealDef = AlgebraDefinitions {A = ℝ} _≡_

postulate
  +ʳ-assoc : RealDef.Associative _+_
  +ʳ-comm : RealDef.Commutative _+_
  +ʳ-idl : RealDef.LeftIdentity 𝟘 _+_
  +ʳ-inv : RealDef.LeftInverse 𝟘 -_ _+_

  *ʳ-assoc : RealDef.Associative _*_
  *ʳ-comm  : RealDef.Commutative _*_
  *ʳ-idl   : RealDef.LeftIdentity 𝟙 _*_

  *ʳ-+-dist : _*_ RealDef.DistributesOverˡ _+_


_/_ : ℝ → ℕ → ℝ
a / n = a * inv n

instance
  YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
  YesSym = record {maybe_sym = sym}

  NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
  NoSym = record {maybe_sym = λ x → x}

data ℂ : Set where
  _+_i : (re im : ℝ) → ℂ

re : ℂ → ℝ
re (a + b i) = a
im : ℂ → ℝ
im (a + b i) = b

complex-eta : (c : ℂ) → c ≡ re c + im c i
complex-eta (a + b i) = refl

--postulate
--  ℂ : Set
--  _+_i : ℝ → ℝ → ℂ
--  re : ℂ → ℝ
--  im : ℂ → ℝ
--  re-con : ∀ a b → re (a + b i) ≡ a
--  im-con : ∀ a b → im (a + b i) ≡ b
--  complex-eta : (c : ℂ) → c ≡ re c + im c i


fromℕᶜ : ℕ → ℂ
fromℕᶜ n = fromℕ n + 𝟘 i 

𝟘ᶜ = fromℕᶜ 0
𝟙ᶜ = fromℕᶜ 1

_+ᶜ_ : ℂ → ℂ → ℂ
--(a + b i) +ᶜ (c + d i) = (a + c) + (b + d) i
a +ᶜ b = (re a + re b) + (im a + im b) i

_*ᶜ_ : ℂ → ℂ → ℂ
--(a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d - b * c) i
a *ᶜ b = (re a * re b - im a * im b) + (re a * im b - re a * re b) i

e^i_ : ℝ → ℂ
e^i_ x = (cos x) + (sin x) i

-ω : ℕ → ℕ → ℂ
-ω n k = e^i (- fromℕ 2 * π * fromℕ k / n)

open AlgebraDefinitions {A = ℂ} _≡_

+ᶜ-assoc-pm : ∀ {rx} {ix} {ry} {iy} {rz} {iz} →
              ((rx + ry + rz) + (ix + iy + iz) i) ≡
              ((rx + (ry + rz)) + (ix + (iy + iz)) i)
+ᶜ-assoc-pm = cong₂ _+_i (+ʳ-assoc _ _ _) (+ʳ-assoc _ _ _) 


+ᶜ-assoc′ : Associative _+ᶜ_
--+ᶜ-assoc′ (rx + ix i) (ry + iy i) (rz + iz i) = cong₂ _+_i (+-assoc _ _ _) (+-assoc _ _ _)
+ᶜ-assoc′ x y z = cong₂ _+_i ? ? --(+-assoc _ _ _) (+-assoc _ _ _)

+ᶜ-assoc : Associative _+ᶜ_
+ᶜ-assoc x y z = maybe_sym f14 where
  f1 : ∀ x0 x1 → (_+_ x0 x1) ≡ (_+_ x1 x0)
  f1 x0 x1 = maybe_sym (+ʳ-comm x0 x1)
  f3 : ∀ x0 x1 x2 → (_+_ x2 (_+_ x1 x0)) ≡ (_+_ (_+_ x2 x1) x0)
  f3 x0 x1 x2 = let t = +ʳ-assoc in ? --maybe_sym (+ʳ-assoc x0 x1 x2)
  f22 : ∀ x0 x1 x2 → (_+_ x2 (_+_ x0 x1)) ≡ (_+_ (_+_ x2 x0) x1)
  f22 x0 x1 x2 = ? -- rectify [f3]
  f24 : ∀ x0 x1 x2 → (_+_ x0 (_+_ x2 x1)) ≡ (_+_ (_+_ x0 x2) x1)
  f24 x0 x1 x2 = (f22 x2 x1 x0)
  f25 : ∀ x0 x1 → (_+_ x1 x0) ≡ (_+_ x0 x1)
  f25 x0 x1 = (f1 x1 x0)
  f100 : ∀ x0 x1 x2 → (_+_ (_+_ x1 x2) x0) ≡ (_+_ x2 (_+_ x1 x0))
  f100 x0 x1 x2 = rw (λ ❌ → (_+_ (❌) x0)) (λ ❌ → (_+_ x2 (_+_ x1 x0))) (sym (f24 x2 x0 x1)) (f25 x1 x2)
  f113 : ∀ x0 x1 x2 → (_+_ x1 (_+_ x2 x0)) ≡ (_+_ x2 (_+_ x1 x0))
  f113 x0 x1 x2 = rw (λ ❌ → (❌)) (λ ❌ → (_+_ x2 (_+_ x1 x0))) (f100 x0 x1 x2) (sym (f24 x1 x0 x2))
  f506 : (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f506 = ? -- trivial_inequality_removal []
  f131 : (ℂ._+_i (_+_ (re (z)) (_+_ (re (y)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f131 = rw (λ ❌ → (ℂ._+_i (❌) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (λ ❌ → (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (f506) (f113 (re (x)) (re (y)) (re (z)))
  f129 : (ℂ._+_i (_+_ (re (z)) (_+_ (re (x)) (re (y)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f129 = rw (λ ❌ → (ℂ._+_i (_+_ (re (z)) (❌)) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (λ ❌ → (ℂ._+_i (_+_ (re (y)) (_+_ (re (z)) (re (x)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (f131) (f25 (re (x)) (re (y)))
  f127 : (ℂ._+_i (_+_ (re (z)) (_+_ (re (x)) (re (y)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (_+_ (re (y)) (re (z))) (re (x))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f127 = rw (λ ❌ → (ℂ._+_i (_+_ (re (z)) (_+_ (re (x)) (re (y)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (λ ❌ → (ℂ._+_i (❌) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (f129) (f24 (re (y)) (re (x)) (re (z)))
  f125 : (ℂ._+_i (_+_ (re (z)) (_+_ (re (x)) (re (y)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f125 = rw (λ ❌ → (ℂ._+_i (_+_ (re (z)) (_+_ (re (x)) (re (y)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (λ ❌ → (ℂ._+_i (❌) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (f127) (f25 (re (x)) (_+_ (re (y)) (re (z))))
  f123 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (y)) (_+_ (im (z)) (im (x))))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))
  f123 = rw (λ ❌ → (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (λ ❌ → (ℂ._+_i (❌) (_+_ (im (y)) (_+_ (im (z)) (im (x)))))) (sym (f125)) (f25 (_+_ (re (x)) (re (y))) (re (z)))
  f116 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (_+_ (im (y)) (im (z))) (im (x)))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (_+_ (im (y)) (im (z))) (im (x))))
  f116 = rw (λ ❌ → (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (❌))) (λ ❌ → (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (❌))) (f123) (f24 (im (y)) (im (x)) (im (z)))
  f111 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (x)) (_+_ (im (y)) (im (z))))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (im (x)) (_+_ (im (y)) (im (z)))))
  f111 = rw (λ ❌ → (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (❌))) (λ ❌ → (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (❌))) (f116) (f25 (im (x)) (_+_ (im (y)) (im (z))))
  f35 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (x)) (_+_ (im (y)) (im (z))))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (_+_ (im (x)) (im (y))) (im (z))))
  f35 = rw (λ ❌ → (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (x)) (_+_ (im (y)) (im (z)))))) (λ ❌ → (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (❌))) (f111) (f24 (im (x)) (im (z)) (im (y)))
  f21 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (x)) (_+_ (im (y)) (im (z))))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (_+_ (im (x)) (im (y))) (im (z))))
  f21 = (f35)
  f14 : (ℂ._+_i (_+_ (re (x)) (_+_ (re (y)) (re (z)))) (_+_ (im (x)) (_+_ (im (y)) (im (z))))) ≡ (ℂ._+_i (_+_ (_+_ (re (x)) (re (y))) (re (z))) (_+_ (_+_ (im (x)) (im (y))) (im (z))))
  f14 = (f21)





+ᶜ-comm : Commutative _+ᶜ_
+ᶜ-comm x y = ?

*ᶜ-assoc :  Associative _*ᶜ_

ex : String
ex = print-prog ([ kdata ℕ ]
                 ++ [ kfun-ty (-_) ] 
                 ++ [ kfun-ty _+_ ] 
                 ++ [ kfun-ty _*_ ]
                 ++ [ kfun-ty fromℕ ] 
                 ++ [ kthm +ʳ-comm ]
                 ++ [ kthm *ʳ-comm ]
                 ++ [ kthm +ʳ-assoc ]
                 ++ [ kthm *ʳ-assoc ]
                 ++ [ kthm +ʳ-idl ]
                 ++ [ kthm *ʳ-idl ]
                 ++ [ kthm +ʳ-inv ]
                 ++ [ kthm *ʳ-+-dist ]
                 -- Complex
                 --++ [ kdata ℂ ]
                 ++ [ kfun-ty _+_i ] 
                 ++ kfun re 
                 ++ kfun im 
                 --++ [ kthm re-con ] 
                 --++ [ kthm im-con ] 
                 ++ [ kthm complex-eta ]
                 ++ kfun _+ᶜ_
                 ++ [ kgoal *ᶜ-assoc ])

  
open import Reflection hiding (_>>=_;  pure; _>>_)
open import Reflection.AST.Term
open import Reflection.AST.Argument
open import Reflection.AST.DeBruijn
open import Reflection.TCM.Effectful
open import Reflection.TCM.Instances

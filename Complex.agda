open import Data.List
open import Data.String using (String)
open import Text.Printf
open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as ℕ
open import Function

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

instance
  YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
  YesSym = record {maybe_sym = sym}

  NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
  NoSym = record {maybe_sym = λ x → x}
  {-# INCOHERENT YesSym NoSym #-}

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
--(a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d + b * c) i
a *ᶜ b = (re a * re b - im a * im b) + (re a * im b + im a * re b) i

e^i_ : ℝ → ℂ
e^i_ x = (cos x) + (sin x) i

-ωᶜ : ℕ → ℕ → ℂ
-ωᶜ n k = e^i (- fromℕ 2 * π * fromℕ k / n)

open AlgebraDefinitions {A = ℂ} _≡_


+ᶜ-assoc : Associative _+ᶜ_
+ᶜ-assoc x y z = (maybe_sym vampagda-f90) where
  vampagda-f3 : ∀ x0 x1 x2 → (_+_ x0 (_+_ x1 x2)) ≡ (_+_ (_+_ x0 x1) x2)
  vampagda-f3 x0 x1 x2 = (maybe_sym (+ʳ-assoc x0 x1 x2))
  vampagda-f14 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z))) → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f14 l0 = l0
  vampagda-f18 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z))) → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f18 l0 = (vampagda-f14 l0)
  vampagda-f21 : ∀ x0 x1 x2 → (_+_ x1 (_+_ x2 x0)) ≡ (_+_ (_+_ x1 x2) x0)
  vampagda-f21 x0 x1 x2 = (vampagda-f3 x1 x2 x0)
  vampagda-f31 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z))) → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f31 l0 = (vampagda-f18 l0)
  vampagda-f88 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (im x) (_+_ (im y) (im z)))) → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f88 l0 = (vampagda-f31 (subst (λ ❌ → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) ❌)) (vampagda-f21 (im z) (im x) (im y)) l0))
  vampagda-f89 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f89 l0 = (vampagda-f88 (subst (λ ❌ → (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i ❌ (_+_ (im x) (_+_ (im y) (im z))))) (vampagda-f21 (re z) (re x) (re y)) l0))
  vampagda-f90 : (ℂ._+_i (_+_ (re x) (_+_ (re y) (re z))) (_+_ (im x) (_+_ (im y) (im z)))) ≡ (ℂ._+_i (_+_ (_+_ (re x) (re y)) (re z)) (_+_ (_+_ (im x) (im y)) (im z)))
  vampagda-f90 = (vampagda-f89 refl)


+ᶜ-comm : Commutative _+ᶜ_
+ᶜ-comm x y = (maybe_sym vampagda-f43) where
  vampagda-f1 : ∀ x0 x1 → (_+_ x1 x0) ≡ (_+_ x0 x1)
  vampagda-f1 x0 x1 = (maybe_sym (+ʳ-comm x0 x1))
  vampagda-f15 : (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) → (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f15 l0 = l0
  vampagda-f19 : (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) → (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f19 l0 = (vampagda-f15 l0)
  vampagda-f20 : ∀ x0 x1 → (_+_ x1 x0) ≡ (_+_ x0 x1)
  vampagda-f20 x0 x1 = (vampagda-f1 x0 x1)
  vampagda-f33 : (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) → (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f33 l0 = (vampagda-f19 l0)
  vampagda-f41 : (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) ≡ (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im x) (im y))) → (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f41 l0 = (vampagda-f33 (subst (λ ❌ → (ℂ._+_i (_+_ (re y) (re x)) ❌) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))) (sym (vampagda-f20 (im x) (im y))) (sym l0)))
  vampagda-f42 : (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) → (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f42 l0 = (vampagda-f41 (subst (λ ❌ → (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y))) ≡ (ℂ._+_i ❌ (_+_ (im x) (im y)))) (sym (vampagda-f20 (re x) (re y))) l0))
  vampagda-f43 : (ℂ._+_i (_+_ (re y) (re x)) (_+_ (im y) (im x))) ≡ (ℂ._+_i (_+_ (re x) (re y)) (_+_ (im x) (im y)))
  vampagda-f43 = (vampagda-f42 refl)


-- All of these can be proven
*ʳ-+-distr : _*_ RealDef.DistributesOverʳ _+_
*ʳ-+-distr = ? 
*ʳ-[-]-distl : _*_ RealDef.DistributesOverˡ _-_
*ʳ-[-]-distl = ? 
*ʳ-[-]-distr : _*_ RealDef.DistributesOverʳ _-_
*ʳ-[-]-distr = ?
-[x+y]≡-x-y : ∀ x y → - (x + y) ≡ (- x) - y
-[x+y]≡-x-y = ?

{-
*ᶜ-assoc-helper₁-x : {rx ry ix iy rz iz : ℝ} →
 (rx * ry - ix * iy) * rz - (rx * iy + ix * ry) * iz ≡
 rx * ry * rz - rx * iy * iz - ix * ry * iz - ix * iy * rz
*ᶜ-assoc-helper₁-x {rx} {ry} {ix} {iy} {rz} {iz} = ?

*ᶜ-assoc-helper₁-y : {rx ry ix iy rz iz : ℝ} →
 rx * ry * rz - rx * iy * iz - ix * ry * iz - ix * iy * rz ≡
 (rx * (ry * rz) - rx * (iy * iz)) - (ix * (ry * iz) + ix * (iy * rz))
*ᶜ-assoc-helper₁-y {rx} {ry} {ix} {iy} {rz} {iz} = ?

*ᶜ-assoc-helper₁-z : {rx ry ix iy rz iz : ℝ} →
 (rx * (ry * rz) - rx * (iy * iz)) - (ix * (ry * iz) + ix * (iy * rz)) ≡
 rx * (ry * rz - iy * iz) - ix * (ry * iz + iy * rz) 
*ᶜ-assoc-helper₁-z {rx} {ry} {ix} {iy} {rz} {iz} = ?
-}

{- 
*ᶜ-assoc-helper₁ : {rx ry ix iy rz iz : ℝ} →
 (rx * ry - ix * iy) * rz - (rx * iy + ix * ry) * iz ≡
 rx * (ry * rz - iy * iz) - ix * (ry * iz + iy * rz)
--*ᶜ-assoc-helper₁ = *ᶜ-assoc-helper₁-x ⊡ *ᶜ-assoc-helper₁-y ⊡ *ᶜ-assoc-helper₁-z  


*ᶜ-assoc-helper₁ {rx} {ry} {ix} {iy} {rz} {iz} = begin
 (rx * ry - ix * iy) * rz - (rx * iy + ix * ry) * iz
   ≡⟨ cong₂ _-_ (*ʳ-[-]-distr _ _ _) (*ʳ-+-distr _ _ _) ⟩
 (rx * ry * rz - ix * iy * rz) - (rx * iy * iz + ix * ry * iz)
   ≡⟨ cong ((_ - _) +_) (-[x+y]≡-x-y _ _) ⊡ sym (+ʳ-assoc _ _ _) ⟩
 rx * ry * rz - ix * iy * rz + (- rx * iy * iz) + (- ix * ry * iz)
   ≡⟨ cong (_+ _) (+ʳ-assoc _ _ _ ⊡ cong (_ +_) (+ʳ-comm _ _) ⊡ sym (+ʳ-assoc _ _ _))⟩
 rx * ry * rz - rx * iy * iz - ix * iy * rz - ix * ry * iz
   ≡⟨ +ʳ-assoc _ _ _ ⊡ cong ((_ - _) +_) (+ʳ-comm _ _) ⊡ sym (+ʳ-assoc _ _ _) ⟩
 rx * ry * rz - rx * iy * iz - ix * ry * iz - ix * iy * rz
   ≡⟨ +ʳ-assoc _ _ _ ⊡ cong ((_ - _) +_) (sym (-[x+y]≡-x-y _ _)) ⟩
 (rx * ry * rz - rx * iy * iz) - (ix * ry * iz + ix * iy * rz)
   ≡⟨ cong₂ _-_ (cong₂ _-_ (*ʳ-assoc _ _ _) (*ʳ-assoc _ _ _))
                (cong₂ _+_ (*ʳ-assoc _ _ _) (*ʳ-assoc _ _ _))  ⟩
 (rx * (ry * rz) - rx * (iy * iz)) - (ix * (ry * iz) + ix * (iy * rz))
   ≡⟨ cong₂ _-_ (sym ((*ʳ-[-]-distl _ _ _))) (sym ((*ʳ-+-distl _ _ _))) ⟩
 rx * (ry * rz - iy * iz) - ix * (ry * iz + iy * rz) 
   ∎ where open ≡-Reasoning
-}

{-
*ᶜ-assoc-helper₂ : {rx ry ix iy rz iz : ℝ} →
   (rx * ry - ix * iy) * iz + (rx * iy + ix * ry) * rz ≡
   rx * (ry * iz + iy * rz) + ix * (ry * rz - iy * iz)
*ᶜ-assoc-helper₂ {rx} {ry} {ix} {iy} {rz} {iz} = ?
-}


*ᶜ-assoc :  Associative _*ᶜ_
*ᶜ-assoc x y z = ? 
--*ᶜ-assoc (rx + ix i) (ry + iy i) (rz + iz i) = cong₂ _+_i *ᶜ-assoc-helper₁ *ᶜ-assoc-helper₂ 


*ᶜ-comm :  Commutative _*ᶜ_
*ᶜ-comm = ?

*ᶜ-idl : LeftIdentity 𝟙ᶜ _*ᶜ_
*ᶜ-idl x = ?

*ᶜ-+ᶜ-distl : _*ᶜ_ DistributesOverˡ _+ᶜ_
*ᶜ-+ᶜ-distl x y z = ? 

ωᶜ-n-0 : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
ωᶜ-n-0 x = ?
  
ωᶜ-n-mn : ∀ x y → -ωᶜ x ((1 ℕ.+ x) ℕ.* y) ≡ 𝟙ᶜ
ωᶜ-n-mn x y = ?

*-inv-unique : ∀ x y → fromℕ (1 ℕ.+ x) * y ≡ 𝟙 → y ≡ inv x

xsimp : ∀ x y → y ℕ.+ x ℕ.* suc y ≡ x ℕ.+ y ℕ.+ (x ℕ.* y)

xt : ∀ x y → fromℕ (suc x ℕ.* suc y) * (inv x * inv y) ≡ 𝟙
xt x y = cong (_* (inv x * inv y)) (fromℕ-* (suc x) _) 
        ⊡ cong ((fromℕ (suc x) * fromℕ (suc y)) *_) (*ʳ-comm _ _)
        ⊡ (*ʳ-assoc _ _ _)
        ⊡ cong (fromℕ (suc x) *_) (sym (*ʳ-assoc _ _ _) ⊡ cong (_* inv _) (inv-mul _) ⊡ *ʳ-idl (inv x))
        ⊡ inv-mul x

xr : ∀ x y → inv x * inv y ≡ inv (y ℕ.+ x ℕ.* suc y)
xr x y = *-inv-unique _ _ (xt x y)

*-inv-prod : ∀ x y → inv x * inv y ≡ inv (x ℕ.+ y ℕ.+ (x ℕ.* y))  
*-inv-prod x y = xr x y ⊡ cong inv (xsimp x y)


ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
ωᶜ-xy-xk x y k =
    cong₂ _+_i (cong (cos ∘ -_) simp) (cong (sin ∘ -_) simp)
    where
      simp : fromℕ 2 * π * fromℕ (k ℕ.+ x ℕ.* k) / (x ℕ.+ y ℕ.+ x ℕ.* y) ≡
             fromℕ 2 * π * fromℕ k / y
      simp = (*ʳ-assoc _ _ _
                 ⊡ cong (fromℕ 2 * π *_) 
                        (cong₂ _*_ (fromℕ-* (1 ℕ.+ x) k ⊡ *ʳ-comm _ _) (sym (*-inv-prod x y))
                         ⊡ *ʳ-assoc _ _ _
                         ⊡ cong (_ *_) (sym (*ʳ-assoc _ _ _) ⊡ cong (_* _) (inv-mul _) ⊡ *ʳ-idl _))
                 ⊡ sym (*ʳ-assoc _ _ _))


ex : String
ex = print-prog ([ kdata ℕ ]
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
                 --++ [ kthm *ʳ-[-]-distl ]
                 --++ [ kthm *ʳ-[-]-distr ]
                 --++ [ kthm -[x+y]≡-x-y  ]
                 --++ [ kthm *ʳ-+-distr   ]

                 -- Complex
                 ++ [ kty ℂ ]
                 ++ [ kfun-ty _+_i ] 
                 ++ kfun re 
                 ++ kfun im 
                 ++ [ kthm complex-eta ]
                 ++ kfun _+ᶜ_
                 ++ kfun _*ᶜ_
                 ++ [ kthm +ᶜ-assoc ]
                 ++ [ kthm +ᶜ-comm ]
                 ++ [ kthm *-inv-unique  ]
                 --++ [ kthm xsimp  ]
                 ++ [ kthm xt  ]
                 ++ [ kthm xr  ]
                 ++ [ kgoal *-inv-prod  ]
                 --++ [ kgoal ωᶜ-xy-xk  ]
                 )


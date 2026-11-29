open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as ℕ using (suc-injective)
import Algebra.Structures as AlgebraStructures
import Algebra.Definitions as AlgebraDefinitions
open import Function using (_∘_)

infixl 10 _⊡_
_⊡_ = trans


record Complex : Set₁ where
  infix  8 -_
  infixl 7 _*_
  infixl 6 _+_
  field
    ℂ : Set

    _+_ : ℂ → ℂ → ℂ
    -_  : ℂ → ℂ
    _*_ : ℂ → ℂ → ℂ
    𝟘  : ℂ
    𝟙  : ℂ

    -- exp (-i2πk / (1 + n))
    -ω : (N : ℕ) → (k : ℕ) → ℂ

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

    ω-n-0  : ∀ {n}   → -ω n 0 ≡ 𝟙
    -- -ω n mn = e^(2πmn/n) = e^(2πm) = 𝟙 | n ≢ 0
    -- n = 1 + n′
    -- -ω′ n k = -ω (1 + n) k
    -- -ω (1 + n′) ((1+n′)m) = -ω′ n′ ((1+n′)m)
    ω-n-mn : ∀ {n m} → -ω n ((1 ℕ.+ n) ℕ.* m) ≡ 𝟙

    -- -ω xy xk = -ω x k | x ≢ 0, y ≢ 0
    -- => x = 1 + x′, y = 1 + y′
    -- -ω ((1 + x′)(1 + y′))   ((1 + x′)k) = -ω (1 + y′) k
    -- -ω (1 + x′ + y′ + x′y′) ((1 + x′)k) = -ω (1 + y′) k
    -- => -ω′ n k = -ω (1 + n) k 
    -- -ω′ (x′ + y′ + x′y′) ((1 + x′)k) = -ω′ y′ k
    ω-xy-xk : ∀ {x y k} → -ω (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ω y k 

    ω-n-x+y : ∀ {n x y} → -ω n (x ℕ.+ y) ≡ -ω n x * -ω n y


record Real : Set₁ where
  field
    ℝ     : Set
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


  open AlgebraDefinitions {A = ℝ} _≡_
  field
    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity 𝟘 _+_
    +-invl : LeftInverse 𝟘 -_ _+_

    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

    *-+-distl : _*_ DistributesOverˡ _+_

    -- 1 / (1 + x)
    inv : (x : ℕ) → ℝ
    inv-mull : ∀ x → fromℕ (suc x) * inv x  ≡ 𝟙
    -- 1 / xy = 1/x * 1/y | x ≢ 0, y ≢ 0
    -- x = 1 + x′, y = 1 + y′
    -- 1 / (1+x′)(1+y′) = 1 / (1 + x′ + y′ + x′y′) = 1 / (1+x′) * 1 / (1+y′)
    -- inv x′ = 1 / (1 + x′)
    -- inv (x′ + y′ + x′y′) = inv x′ * inv y′

  inv-mulr : ∀ x → inv x * fromℕ (suc x) ≡ 𝟙
  inv-mulr x = *-comm _ _ ⊡ inv-mull x


  _/_ : ℝ → ℕ → ℝ
  a / n = a * inv n

  field
    sin : ℝ → ℝ
    cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡   cos x
    sin[2πn] : ∀ n → sin (fromℕ 2 * π * fromℕ n) ≡ 𝟘
    cos[2πn] : ∀ n → cos (fromℕ 2 * π * fromℕ n) ≡ 𝟙
    sin[x+y] : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y] : ∀ x y → cos (x + y) ≡ cos x * cos y - sin x * sin y

  +-idr : RightIdentity 𝟘 _+_
  +-idr x = +-comm _ _ ⊡ +-idl x

  +-invr : RightInverse 𝟘 -_ _+_
  +-invr x = +-comm _ _ ⊡ +-invl x

  *-idr : RightIdentity 𝟙 _*_
  *-idr x = *-comm _ _ ⊡ *-idl x

  *-+-distr : _*_ DistributesOverʳ _+_
  *-+-distr x y z = *-comm _ _ ⊡ *-+-distl _ _ _ ⊡ cong₂ _+_ (*-comm x y) (*-comm x z)

  x-x≡0 : ∀ x → x - x ≡ 𝟘 
  x-x≡0 x = +-comm _ _ ⊡ +-invl x

  -- x+y=0
  -- -x+x+y = -x
  -- y = -x
  inv-unique : ∀ x y → x + y ≡ 𝟘 → x ≡ - y
  inv-unique x y p = let

    u : x + (y - y) ≡ x
    u = cong (x +_) (x-x≡0 y) ⊡ +-idr x

    w : (x + y) - y ≡ x
    w = +-assoc _ _ _ ⊡ u

    z : - y ≡ x 
    z = (sym (cong (_+ - y) p ⊡ +-idl (- y))) ⊡ w
    in sym z
  
  -[-x]≡x : ∀ x → - - x ≡ x
  -[-x]≡x x = sym (inv-unique x (- x) (+-invr x))

  𝟘-unique : ∀ x y → x + y ≡ x → y ≡ 𝟘
  𝟘-unique x y p = let
    t : (- x) + (x + y) ≡ (- x) + x
    t = cong ((- x) +_) p
    in (sym (sym (+-assoc _ _ _) ⊡ (cong (_+ y) (+-invl x)) ⊡ +-idl y)) ⊡ t ⊡ +-invl x

  𝟘-right : RightZero 𝟘 _*_
  𝟘-right x = let
    t : x * 𝟘 + x * 𝟘 ≡ x * 𝟘
    t = sym (cong (x *_) (sym (+-idl 𝟘)) ⊡ *-+-distl x 𝟘 𝟘)
    in 𝟘-unique _ _ t

  𝟘-left : LeftZero 𝟘 _*_
  𝟘-left x = *-comm _ _ ⊡ 𝟘-right x

  -0≡0 : - 𝟘 ≡ 𝟘
  -0≡0 = sym (inv-unique _ _ (+-idl 𝟘))
  
  -- Non-ring equation
  x≡-x⇒x≡0 : ∀ x → x ≡ - x → x ≡ 𝟘
  x≡-x⇒x≡0 x p = let

    t : x + x ≡ 𝟘
    t = cong (_ +_) p ⊡ x-x≡0 x

    u : fromℕ 2 * x ≡ 𝟘
    u = cong (_* x) (fromℕ-+ 1 1) ⊡ *-+-distr _ _ _ ⊡ cong₂ _+_ (*-idl x) (*-idl x) ⊡ t

    r : x ≡ 𝟘
    r = sym (*-idl _) ⊡ cong (_* x) (sym (inv-mulr 1)) ⊡ *-assoc _ _ _ ⊡ cong (inv 1 *_) u ⊡ 𝟘-right _ 

    in r

  x[-y]≡-[xy] : ∀ x y → x * (- y) ≡ - (x * y)
  x[-y]≡-[xy] x y = let
    t : x * (y - y) ≡ 𝟘
    t = cong (_ *_) (x-x≡0 _) ⊡ 𝟘-right x

    u : x * y + x * (- y) ≡ 𝟘
    u = sym (*-+-distl _ _ _) ⊡ t

    in inv-unique _ _ (+-comm _ _ ⊡ u)
    
  *-[-]-distl : _*_ DistributesOverˡ _-_
  *-[-]-distl x y z = *-+-distl x y (- z) ⊡ cong₂ _+_ refl (x[-y]≡-[xy] _ _)

  *-[-]-distr : _*_ DistributesOverʳ _-_
  *-[-]-distr x y z = *-comm _ _ ⊡ *-[-]-distl _ _ _ ⊡ cong₂ _-_ (*-comm x y) (*-comm x z)

  -x≡x[-1] : ∀ x → - x ≡ x * (- 𝟙)
  -x≡x[-1] x = cong -_ (sym (*-idr x)) ⊡ sym (x[-y]≡-[xy] x 𝟙)

  -[x+y]≡-x-y : ∀ x y → - (x + y) ≡ (- x) - y
  -[x+y]≡-x-y x y = -x≡x[-1] (x + y) ⊡ *-+-distr _ _ _ ⊡ cong₂ _+_ (sym (-x≡x[-1] _)) (sym (-x≡x[-1] _))

  -[x-y]≡-x+y : ∀ x y → - (x - y) ≡ (- x) + y
  -[x-y]≡-x+y x y = -[x+y]≡-x-y _ _ ⊡ cong (_ +_) (-[-x]≡x y)

  ------------
  -- Inv facts
  -- x*y = 1 => y = 1/x
  -- (1/x)xy = 1/x => y = 1/x
  *-inv-unique : ∀ x y → fromℕ (1 ℕ.+ x) * y ≡ 𝟙 → y ≡ inv x
  *-inv-unique x y p = sym (cong (_* y) (inv-mulr _) ⊡ *-idl _) ⊡  (*-assoc _ _ _)  ⊡ cong (inv x *_) p ⊡ *-idr _

  *-inv-one : ∀ x → inv x ≡ 𝟙 → x ≡ 0
  *-inv-one x p = let 
    t : 𝟙 ≡ fromℕ (suc x)
    t = sym (inv-mull _) ⊡ cong (fromℕ (1 ℕ.+ x) *_) p ⊡ *-idr _
    in sym (suc-injective (fromℕ-inj _ _ t)) 

  *-inv-prod : ∀ x y → inv x * inv y ≡ inv (x ℕ.+ y ℕ.+ (x ℕ.* y))  
  *-inv-prod x y = let
    t : fromℕ (suc x ℕ.* suc y) * (inv x * inv y) ≡ 𝟙
    t = cong (_* (inv x * inv y)) (fromℕ-* (suc x) _) 
        ⊡ cong ((fromℕ (suc x) * fromℕ (suc y)) *_) (*-comm _ _)
        ⊡ (*-assoc _ _ _)
        ⊡ cong (fromℕ (suc x) *_) (sym (*-assoc _ _ _) ⊡ cong (_* inv _) (inv-mull _) ⊡ *-idl (inv x))
        ⊡ inv-mull x

    r : inv x * inv y ≡ inv (y ℕ.+ x ℕ.* suc y) 
    r = *-inv-unique _ _ t
    in r ⊡ cong inv simp
    where
      simp : y ℕ.+ x ℕ.* suc y ≡ x ℕ.+ y ℕ.+ (x ℕ.* y)
      simp = cong (y ℕ.+_) (ℕ.*-distribˡ-+ x 1 _) 
             ⊡ sym (ℕ.+-assoc y _ (x ℕ.* y)) 
             ⊡ cong (ℕ._+ (x ℕ.* y)) (ℕ.+-comm y _ ⊡ cong (ℕ._+ y) (ℕ.*-identityʳ _)) 
 
  ---------------
  -- Trigonometry
  sin0 : sin 𝟘 ≡ 𝟘
  sin0 = x≡-x⇒x≡0 _ (cong sin (sym -0≡0) ⊡ sin[-x] 𝟘)

  cos0 : cos 𝟘 ≡ 𝟙
  cos0 = cong cos (sym (𝟘-right _) ⊡ cong (fromℕ _ *_) (sym (𝟘-right _)) ⊡ sym (*-assoc _ _ _)) ⊡ cos[2πn] 0


module IComplex (r : Real) where

  open Real r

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

  -ᶜ_ : ℂ → ℂ
  -ᶜ (x + y i) = (- x) + (- y) i

  _*ᶜ_ : ℂ → ℂ → ℂ
  (a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d + b * c) i
  --(a,  b )     (c, d)   := (a   c − b   d    ,a   d + b   c)

  thm : ∀ a b → a *ᶜ b ≡ (re a * re b - im a * im b) + (re a * im b + im a * re b) i
  thm (a + b i) (c + d i) = refl

  e^i_ : ℝ → ℂ
  e^i_ x = (cos x) + (sin x) i

  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- fromℕ 2 * π * fromℕ k / n)

  open AlgebraStructures  {A = ℂ} _≡_
  open AlgebraDefinitions {A = ℂ} _≡_

  +ᶜ-assoc : Associative _+ᶜ_
  +ᶜ-assoc (rx + ix i) (ry + iy i) (rz + iz i) = cong₂ _+_i (+-assoc _ _ _) (+-assoc _ _ _)

  +ᶜ-comm : Commutative _+ᶜ_
  +ᶜ-comm (rx + ix i) (ry + iy i) = cong₂ _+_i (+-comm rx ry) (+-comm ix iy)

  +ᶜ-idl : LeftIdentity 𝟘ᶜ _+ᶜ_
  +ᶜ-idl (rx + ix i) = cong₂ _+_i (+-idl rx) (+-idl ix)

  +ᶜ-inv : LeftInverse 𝟘ᶜ -ᶜ_ _+ᶜ_
  +ᶜ-inv (x + y i) = cong₂ _+_i (+-invl x) (+-invl y)

  lemma : ∀ x y z → x * y - x * z ≡ x * (y - z)
  lemma x y z = sym (*-[-]-distl x y z) 

  *ᶜ-assoc-helper₁ : {rx ry ix iy rz iz : ℝ} →
   (rx * ry - ix * iy) * rz - (rx * iy + ix * ry) * iz ≡
   rx * (ry * rz - iy * iz) - ix * (ry * iz + iy * rz)
  *ᶜ-assoc-helper₁ {rx} {ry} {ix} {iy} {rz} {iz} = begin
   (rx * ry - ix * iy) * rz - (rx * iy + ix * ry) * iz
     ≡⟨ cong₂ _-_ (*-[-]-distr _ _ _) (*-+-distr _ _ _) ⟩
   (rx * ry * rz - ix * iy * rz) - (rx * iy * iz + ix * ry * iz)
     ≡⟨ cong ((_ - _) +_) (-[x+y]≡-x-y _ _) ⊡ sym (+-assoc _ _ _) ⟩
   rx * ry * rz - ix * iy * rz + (- rx * iy * iz) + (- ix * ry * iz)
     ≡⟨ cong (_+ _) (+-assoc _ _ _ ⊡ cong (_ +_) (+-comm _ _) ⊡ sym (+-assoc _ _ _))⟩
   rx * ry * rz - rx * iy * iz - ix * iy * rz - ix * ry * iz
     ≡⟨ +-assoc _ _ _ ⊡ cong ((_ - _) +_) (+-comm _ _) ⊡ sym (+-assoc _ _ _) ⟩
   rx * ry * rz - rx * iy * iz - ix * ry * iz - ix * iy * rz
     ≡⟨ +-assoc _ _ _ ⊡ cong ((_ - _) +_) (sym (-[x+y]≡-x-y _ _)) ⟩
   (rx * ry * rz - rx * iy * iz) - (ix * ry * iz + ix * iy * rz)
     ≡⟨ cong₂ _-_ (cong₂ _-_ (*-assoc _ _ _) (*-assoc _ _ _))
                  (cong₂ _+_ (*-assoc _ _ _) (*-assoc _ _ _))  ⟩
   (rx * (ry * rz) - rx * (iy * iz)) - (ix * (ry * iz) + ix * (iy * rz))
     ≡⟨ cong₂ _-_ (sym ((*-[-]-distl _ _ _))) (sym ((*-+-distl _ _ _))) ⟩
   rx * (ry * rz - iy * iz) - ix * (ry * iz + iy * rz)
   ∎
   where open ≡-Reasoning

  *ᶜ-assoc-helper₂ : {rx ry ix iy rz iz : ℝ} →
   (rx * ry - ix * iy) * iz + (rx * iy + ix * ry) * rz ≡
   rx * (ry * iz + iy * rz) + ix * (ry * rz - iy * iz)
  *ᶜ-assoc-helper₂ {rx} {ry} {ix} {iy} {rz} {iz} = begin
   (rx * ry - ix * iy) * iz + (rx * iy + ix * ry) * rz
     ≡⟨ cong₂ _+_ (*-[-]-distr _ _ _) (*-+-distr _ _ _) ⟩
   (rx * ry * iz - ix * iy * iz) + (rx * iy * rz + ix * ry * rz)
     ≡⟨ +-assoc _ _ _  
        ⊡ cong (_ +_) (+-comm _ _ ⊡ +-assoc _ _ _)
        ⊡ sym (+-assoc _ _ _) ⟩
   rx * ry * iz + rx * iy * rz + (ix * ry * rz - ix * iy * iz)
     ≡⟨ cong₂ _+_ (cong₂ _+_ (*-assoc _ _ _) (*-assoc _ _ _))
                  (cong₂ _-_ (*-assoc _ _ _) (*-assoc _ _ _)) ⟩
   rx * (ry * iz) + rx * (iy * rz) + (ix * (ry * rz) - ix * (iy * iz))
     ≡⟨ cong₂ _+_ (sym (*-+-distl _ _ _)) (sym (*-[-]-distl _ _ _)) ⟩
   rx * (ry * iz + iy * rz) + ix * (ry * rz - iy * iz)
   ∎
   where open ≡-Reasoning

  *ᶜ-assoc : Associative _*ᶜ_
  *ᶜ-assoc (rx + ix i) (ry + iy i) (rz + iz i) = cong₂ _+_i *ᶜ-assoc-helper₁ *ᶜ-assoc-helper₂ 

  *ᶜ-comm : Commutative _*ᶜ_
  *ᶜ-comm (rx + ix i) (ry + iy i) = 
    cong₂ _+_i (cong₂ _-_ (*-comm _ _) (*-comm _ _))
               (+-comm _ _ ⊡ cong₂ _+_ (*-comm _ _) (*-comm _ _))

  *ᶜ-idl : LeftIdentity 𝟙ᶜ _*ᶜ_
  *ᶜ-idl (rx + ix i) = 
    cong₂ _+_i (cong₂ _+_ (*-idl _) (cong -_ (𝟘-left _) ⊡ -0≡0) ⊡ +-idr _)
               (cong₂ _+_ (*-idl _) (𝟘-left _) ⊡ +-idr _)

  *ᶜ-+ᶜ-distl : _*ᶜ_ DistributesOverˡ _+ᶜ_
  *ᶜ-+ᶜ-distl (rx + ix i) (ry + iy i) (rz + iz i) 
    = cong₂ _+_i distl-re distl-im
    where
      open ≡-Reasoning
      distl-re : _
      distl-re = begin
        rx * (ry + rz) - ix * (iy + iz)
          ≡⟨ cong₂ _-_ (*-+-distl _ _ _) (*-+-distl _ _ _) ⟩ 
        rx * ry + rx * rz - (ix * iy + ix * iz)
          ≡⟨ cong (_ +_) (-[x+y]≡-x-y _ _)
             ⊡ +-assoc _ _ _ 
             ⊡ cong (_ +_) (sym (+-assoc _ _ _) ⊡ cong (_+ _) (+-comm _ _))
             ⊡ sym (+-assoc _ _ _)
             ⊡ cong (_+ _) (sym (+-assoc _ _ _))
             ⊡ +-assoc _ _ _ ⟩
        rx * ry - ix * iy + (rx * rz - ix * iz)
        ∎

      distl-im : _
      distl-im = begin
        rx * (iy + iz) + ix * (ry + rz)
          ≡⟨ cong₂ _+_ (*-+-distl _ _ _) (*-+-distl _ _ _) ⟩
        rx * iy + rx * iz + (ix * ry + ix * rz)
          ≡⟨ +-assoc _ _ _
             ⊡ cong (_ +_) (+-comm _ _)
             ⊡ sym (+-assoc _ _ _)
             ⊡ cong (_+ _) (sym (+-assoc _ _ _))
             ⊡ +-assoc _ _ _
             ⊡ cong ((_ + _) +_) (+-comm _ _)
           ⟩
        rx * iy + ix * ry + (rx * iz + ix * rz)
        ∎

  *ᶜ-+ᶜ-distr : _*ᶜ_ DistributesOverʳ _+ᶜ_
  *ᶜ-+ᶜ-distr x y z = *ᶜ-comm _ _ ⊡ *ᶜ-+ᶜ-distl x y z ⊡ cong₂ _+ᶜ_ (*ᶜ-comm _ _) (*ᶜ-comm _ _)

  ωᶜ-n-0 : ∀ n → -ωᶜ n 0 ≡ 𝟙ᶜ
  ωᶜ-n-0 n = cong₂ _+_i (cong cos (cong -_ (*-assoc _ _ _ ⊡ (cong ((_ * _) *_) (𝟘-left _)) ⊡ 𝟘-right _) ⊡ -0≡0) ⊡ cos0)
                        (cong sin (cong -_ (*-assoc _ _ _ ⊡ (cong ((_ * _) *_) (𝟘-left _)) ⊡ 𝟘-right _) ⊡ -0≡0) ⊡ sin0)

  ωᶜ-n-mn : ∀ n m → -ωᶜ n ((1 ℕ.+ n) ℕ.* m) ≡ 𝟙ᶜ
  ωᶜ-n-mn n m =
    -- We just need to know that sin(2πn) = 0, and cos(2πn) = 1
    cong₂ _+_i (cos[-x] _ ⊡ cong cos simp ⊡ cos[2πn] m)
               (sin[-x] _ ⊡ cong (-_ ∘ sin) simp ⊡ cong -_ (sin[2πn] m) ⊡ -0≡0) 
    where
      simp : fromℕ 2 * π * fromℕ (suc n ℕ.* m) * inv n ≡ fromℕ 2 * π * fromℕ m 
      simp = *-assoc _ _ _ 
             ⊡ cong ((_ * _) *_) (cong (_* _) (fromℕ-* (suc n) m ⊡ *-comm _ _)
                            ⊡ *-assoc _ _ _ ⊡ cong (_ *_) (inv-mull _) ⊡ *-idr _)

  -- e^(-i2π(x*k)/xy)
  ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
  ωᶜ-xy-xk x y k = 
    cong₂ _+_i (cong (cos ∘ -_) simp) (cong (sin ∘ -_) simp)
    where
      simp : fromℕ 2 * π * fromℕ (k ℕ.+ x ℕ.* k) / (x ℕ.+ y ℕ.+ x ℕ.* y) ≡
             fromℕ 2 * π * fromℕ k / y
      simp = (*-assoc _ _ _
                 ⊡ cong (fromℕ 2 * π *_) 
                        (cong₂ _*_ (fromℕ-* (1 ℕ.+ x) k ⊡ *-comm _ _) (sym (*-inv-prod x y))
                         ⊡ *-assoc _ _ _
                         ⊡ cong (_ *_) (sym (*-assoc _ _ _) ⊡ cong (_* _) (inv-mull _) ⊡ *-idl _))
                 ⊡ sym (*-assoc _ _ _))

  ωᶜ-n-x+y : ∀ n x y → -ωᶜ n (x ℕ.+ y) ≡ -ωᶜ n x *ᶜ -ωᶜ n y
  ωᶜ-n-x+y n x y = cong₂ _+_i (cos[-x] _ ⊡ cong cos simp ⊡ cos[x+y] _ _)
                              (sin[-x] _ ⊡ cong (-_ ∘ sin) simp ⊡ cong -_ (sin[x+y] _ _))
                   ⊡ cong₂ _+_i (cong₂ _-_ (cong₂ _*_ (sym (cos[-x] _)) (sym (cos[-x] _)))
                                           (sym (cong₂ _*_ (sin[-x] _) (sin[-x] _)
                                                 ⊡ x[-y]≡-[xy] _ _ 
                                                 ⊡ cong -_ (*-comm _ _ 
                                                            ⊡ x[-y]≡-[xy] _ _
                                                            ⊡ cong -_ (*-comm _ _))
                                                            ⊡ -[-x]≡x _)))
                                (-[x+y]≡-x-y _ _
                                 ⊡ +-comm _ _ 
                                 ⊡ cong₂ _+_ (sym (cong₂ _*_ (cos[-x] _) (sin[-x] _) ⊡ x[-y]≡-[xy] _ _))
                                             (sym (cong₂ _*_ (sin[-x] _) (cos[-x] _) ⊡ *-comm _ _ 
                                                   ⊡  x[-y]≡-[xy] _ _ ⊡ cong -_ (*-comm _ _))))

    where
      simp : fromℕ 2 * π * fromℕ (x ℕ.+ y) * inv n 
             ≡ fromℕ 2 * π * fromℕ x * inv n + fromℕ 2 * π * fromℕ y * inv n
      simp = *-assoc _ _ _ 
             ⊡ cong ((_ * _) *_) (cong (_* _) (fromℕ-+ x _) ⊡ (*-+-distr _ _ _))
             ⊡ *-+-distl _ _ _
             ⊡ cong₂ _+_ (sym (*-assoc _ _ _))  (sym (*-assoc _ _ _))

  c : Complex
  c .Complex.ℂ = ℂ
  c .Complex._+_ = _+ᶜ_
  c .Complex.-_ = -ᶜ_
  c .Complex._*_ = _*ᶜ_
  c .Complex.𝟘 = 𝟘ᶜ
  c .Complex.𝟙 = 𝟙ᶜ
  c .Complex.-ω = -ωᶜ
  c .Complex.+-assoc = +ᶜ-assoc
  c .Complex.+-comm = +ᶜ-comm
  c .Complex.+-idl = +ᶜ-idl
  c .Complex.+-inv = +ᶜ-inv
  c .Complex.*-assoc = *ᶜ-assoc
  c .Complex.*-comm = *ᶜ-comm
  c .Complex.*-idl = *ᶜ-idl
  c .Complex.*-+-dist = *ᶜ-+ᶜ-distl
  c .Complex.ω-n-0 {n} = ωᶜ-n-0 n
  c .Complex.ω-n-mn {n}{m} = ωᶜ-n-mn n m
  c .Complex.ω-xy-xk {x}{y}{k} = ωᶜ-xy-xk x y k
  c .Complex.ω-n-x+y {n}{x}{y} = ωᶜ-n-x+y n x y

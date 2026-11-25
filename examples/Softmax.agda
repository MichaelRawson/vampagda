{-# OPTIONS --allow-exec #-}
-- The derivative of softmax, as automatic differentiation computes it, is
-- zero when it is summed: a fact about vectors, with combinators that sum
-- a vector into every element and divide pointwise (VEC).  Division is
-- guarded: inv v * v ≡ one only for v that is not zero (NonZero, a
-- predicate); unguarded, the laws are inconsistent (inv zero * zero ≡ one,
-- so zero ≡ one), and Vampire proves anything.  The theorem holds in every
-- model of VEC; vectors of reals of any length are one (Model).
module Softmax where

open import Relation.Binary.PropositionalEquality
open ≡-Reasoning
open import Data.Nat as ℕ using (ℕ)
open import Vampire

-- Vectors, as far as softmax needs them: sum and max put the sum and the
-- maximum of a vector into each of its elements
record VEC : Set₁ where
  infixl 20 -_
  infixl 10 _*_
  infixl 8 _+_
  field
    Vec : Set
    zero one : Vec
    _+_ _*_ : Vec → Vec → Vec
    -_ inv : Vec → Vec
    sum max exp : Vec → Vec
    NonZero : Vec → Set

    +-assoc : ∀ v w u → (v + w) + u ≡ v + (w + u)
    +-comm : ∀ v w → v + w ≡ w + v
    +-idl : ∀ v → zero + v ≡ v
    +-linv : ∀ v → (- v) + v ≡ zero

    *-assoc : ∀ v w u → (v * w) * u ≡ v * (w * u)
    *-comm : ∀ v w → v * w ≡ w * v
    *-idl : ∀ v → one * v ≡ v
    *-linv : ∀ v → NonZero v → inv v * v ≡ one
    inv-* : ∀ v w → inv (v * w) ≡ inv v * inv w
    *-+-distl : ∀ v w u → v * (u + w) ≡ (v * u) + (v * w)

    neg-sum : ∀ v → - (sum v) ≡ sum (- v)
    neg-* : ∀ v w → - (v * w) ≡ (- v) * w
    neg-zero : - zero ≡ zero
    const-sum : ∀ v w → sum (v * sum w) ≡ sum v * sum w
    plus-sum : ∀ v w → sum (v + w) ≡ sum v + sum w

    nz-exp : ∀ a → NonZero (sum (exp a))

-- Vampire in casc mode, on all cores
casc : Config
casc = record default-config { vampire-args = "--mode" ∷ "casc" ∷ "--cores" ∷ "0" ∷ "-t" ∷ "300" ∷ [] }

-- The theorem, in every model
module Theorem (V : VEC) where
  open VEC V

  -- the derivative of softmax at f, applied to df, and summed
  smd : (f df : Vec) → Vec
  smd f df = let
    x0 = max f
    x1 = exp (f + (- x0))
    x3 = sum x1
    x5 = - sum (df * x1 * inv (x3 * x3))
    x7 = df * inv x3 + x5
    x9 = sum (- (x1 * x7))
    in x9

  smd-zero : ∀ f df → smd f df ≡ zero
  smd-zero = by-vampire-with casc
    ( +-assoc ∷ +-comm ∷ +-idl ∷ +-linv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-linv ∷ inv-*
    ∷ *-+-distl ∷ neg-sum ∷ neg-* ∷ neg-zero ∷ const-sum ∷ plus-sum ∷ nz-exp ∷ [] )

-- The reals, as far as the model needs them: a field (with laws as in
-- Complex), exp, max, and positivity, from which a sum of exponentials is
-- not zero
record Reals : Set₁ where
  infixl 8 _+_
  infixl 10 _*_
  infix 20 -_
  field
    ℝ : Set
    0# 1# : ℝ
    _+_ _*_ : ℝ → ℝ → ℝ
    -_ inv exp : ℝ → ℝ
    max : ℝ → ℝ → ℝ
    Pos : ℝ → Set

    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm : ∀ x y → x + y ≡ y + x
    +-idl : ∀ x → 0# + x ≡ x
    +-inv : ∀ x → (- x) + x ≡ 0#
    *-assoc : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm : ∀ x y → x * y ≡ y * x
    *-idl : ∀ x → 1# * x ≡ x
    *-distl : ∀ x y z → x * (y + z) ≡ x * y + x * z
    *-linv : ∀ x → x ≢ 0# → inv x * x ≡ 1#
    inv-* : ∀ x y → inv (x * y) ≡ inv x * inv y

    exp-pos : ∀ x → Pos (exp x)
    pos-+ : ∀ x y → Pos x → Pos y → Pos (x + y)
    pos-nz : ∀ x → Pos x → x ≢ 0#

-- Vectors of reals of a length n are a model: the operations act
-- pointwise, sum and max put the sum and the maximum of a vector into each
-- element, and a vector is NonZero if none of its elements is zero
module Model (R : Reals) where
  open import Data.Vec using (Vec; []; _∷_; replicate; map; zipWith)
  open import Data.Vec.Properties using (map-replicate; zipWith-replicate)
  open import Data.Vec.Relation.Unary.All using (All; []; _∷_)
  open Reals R

  -- facts of fields that the laws of R give, proved by Vampire
  ring : Hints
  ring = +-assoc ∷ +-comm ∷ +-idl ∷ +-inv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-distl ∷ []

  +-idr : ∀ x → x + 0# ≡ x
  +-idr = by-vampire ring
  *-distr : ∀ x y z → (x + y) * z ≡ x * z + y * z
  *-distr = by-vampire ring
  *-zerol : ∀ x → 0# * x ≡ 0#
  *-zerol = by-vampire-with casc ring
  neg-zero′ : - 0# ≡ 0#
  neg-zero′ = by-vampire ring
  neg-+ : ∀ x y → - (x + y) ≡ (- x) + (- y)
  neg-+ = by-vampire-with casc ring
  neg-*′ : ∀ x y → - (x * y) ≡ (- x) * y
  neg-*′ = by-vampire-with casc (*-zerol ∷ ring)
  swap : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
  swap = by-vampire (+-assoc ∷ +-comm ∷ [])

  -- laws of an operation hold pointwise
  module _ {f : ℝ → ℝ → ℝ} where
    zw-assoc : (∀ x y z → f (f x y) z ≡ f x (f y z)) →
               ∀ {n} (v w u : Vec ℝ n) → zipWith f (zipWith f v w) u ≡ zipWith f v (zipWith f w u)
    zw-assoc a [] [] [] = refl
    zw-assoc a (x ∷ v) (y ∷ w) (z ∷ u) = cong₂ _∷_ (a x y z) (zw-assoc a v w u)

    zw-comm : (∀ x y → f x y ≡ f y x) → ∀ {n} (v w : Vec ℝ n) → zipWith f v w ≡ zipWith f w v
    zw-comm c [] [] = refl
    zw-comm c (x ∷ v) (y ∷ w) = cong₂ _∷_ (c x y) (zw-comm c v w)

    zw-idl : ∀ {e} → (∀ x → f e x ≡ x) → ∀ {n} (v : Vec ℝ n) → zipWith f (replicate n e) v ≡ v
    zw-idl i [] = refl
    zw-idl i (x ∷ v) = cong₂ _∷_ (i x) (zw-idl i v)

    zw-inv : ∀ {e g} → (∀ x → f (g x) x ≡ e) → ∀ {n} (v : Vec ℝ n) → zipWith f (map g v) v ≡ replicate n e
    zw-inv i [] = refl
    zw-inv i (x ∷ v) = cong₂ _∷_ (i x) (zw-inv i v)

  -- map g after zipWith f, as zipWith h after maps (one of them none)
  map-zw : ∀ {g k l : ℝ → ℝ} {f h : ℝ → ℝ → ℝ} → (∀ x y → g (f x y) ≡ h (k x) (l y)) →
           ∀ {n} (v w : Vec ℝ n) → map g (zipWith f v w) ≡ zipWith h (map k v) (map l w)
  map-zw e [] [] = refl
  map-zw e (x ∷ v) (y ∷ w) = cong₂ _∷_ (e x y) (map-zw e v w)

  map-zw₁ : ∀ {g k : ℝ → ℝ} {f h : ℝ → ℝ → ℝ} → (∀ x y → g (f x y) ≡ h (k x) y) →
            ∀ {n} (v w : Vec ℝ n) → map g (zipWith f v w) ≡ zipWith h (map k v) w
  map-zw₁ e [] [] = refl
  map-zw₁ e (x ∷ v) (y ∷ w) = cong₂ _∷_ (e x y) (map-zw₁ e v w)

  zw-distl : ∀ {f g : ℝ → ℝ → ℝ} → (∀ x y z → f x (g y z) ≡ g (f x y) (f x z)) →
             ∀ {n} (v u w : Vec ℝ n) → zipWith f v (zipWith g u w) ≡ zipWith g (zipWith f v u) (zipWith f v w)
  zw-distl d [] [] [] = refl
  zw-distl d (x ∷ v) (y ∷ u) (z ∷ w) = cong₂ _∷_ (d x y z) (zw-distl d v u w)

  -- the sum and the maximum of the elements
  Σ : ∀ {n} → Vec ℝ n → ℝ
  Σ [] = 0#
  Σ (x ∷ v) = x + Σ v

  ⊔ : ∀ {n} → Vec ℝ n → ℝ
  ⊔ [] = 0#
  ⊔ (x ∷ v) = max x (⊔ v)

  Σ-+ : ∀ {n} (v w : Vec ℝ n) → Σ (zipWith _+_ v w) ≡ Σ v + Σ w
  Σ-+ [] [] = sym (+-idl 0#)
  Σ-+ (x ∷ v) (y ∷ w) = begin
    x + y + Σ (zipWith _+_ v w)  ≡⟨ cong (x + y +_) (Σ-+ v w) ⟩
    x + y + (Σ v + Σ w)          ≡⟨ swap x y (Σ v) (Σ w) ⟩
    x + Σ v + (y + Σ w)          ∎

  Σ-neg : ∀ {n} (v : Vec ℝ n) → - Σ v ≡ Σ (map -_ v)
  Σ-neg [] = neg-zero′
  Σ-neg (x ∷ v) = trans (neg-+ x (Σ v)) (cong (- x +_) (Σ-neg v))

  Σ-*-const : ∀ {n} (v : Vec ℝ n) s → Σ (zipWith _*_ v (replicate n s)) ≡ Σ v * s
  Σ-*-const [] s = sym (*-zerol s)
  Σ-*-const (x ∷ v) s = trans (cong (x * s +_) (Σ-*-const v s)) (sym (*-distr x (Σ v) s))

  Σ-pos : ∀ {n} (v : Vec ℝ (ℕ.suc n)) → All Pos v → Pos (Σ v)
  Σ-pos (x ∷ []) (p ∷ []) = subst Pos (sym (+-idr x)) p
  Σ-pos (x ∷ y ∷ v) (p ∷ ps) = pos-+ x (Σ (y ∷ v)) p (Σ-pos (y ∷ v) ps)

  all-exp : ∀ {n} (v : Vec ℝ n) → All Pos (map exp v)
  all-exp [] = []
  all-exp (x ∷ v) = exp-pos x ∷ all-exp v

  all-replicate : ∀ {P : ℝ → Set} {x} n → P x → All P (replicate n x)
  all-replicate ℕ.zero p = []
  all-replicate (ℕ.suc n) p = p ∷ all-replicate n p

  linv : ∀ {n} (v : Vec ℝ n) → All (_≢ 0#) v → zipWith _*_ (map inv v) v ≡ replicate n 1#
  linv [] [] = refl
  linv (x ∷ v) (p ∷ ps) = cong₂ _∷_ (*-linv x p) (linv v ps)

  vec : ℕ → VEC
  vec n = record
    { Vec = Vec ℝ n
    ; zero = replicate n 0#
    ; one = replicate n 1#
    ; _+_ = zipWith _+_
    ; _*_ = zipWith _*_
    ; -_ = map -_
    ; inv = map inv
    ; sum = λ v → replicate n (Σ v)
    ; max = λ v → replicate n (⊔ v)
    ; exp = map exp
    ; NonZero = All (_≢ 0#)
    ; +-assoc = zw-assoc +-assoc
    ; +-comm = zw-comm +-comm
    ; +-idl = zw-idl +-idl
    ; +-linv = zw-inv +-inv
    ; *-assoc = zw-assoc *-assoc
    ; *-comm = zw-comm *-comm
    ; *-idl = zw-idl *-idl
    ; *-linv = linv
    ; inv-* = map-zw inv-*
    ; *-+-distl = λ v w u → zw-distl *-distl v u w
    ; neg-sum = λ v → trans (map-replicate -_ (Σ v) n) (cong (replicate n) (Σ-neg v))
    ; neg-* = map-zw₁ neg-*′
    ; neg-zero = trans (map-replicate -_ 0# n) (cong (replicate n) neg-zero′)
    ; const-sum = λ v w → trans (cong (replicate n) (Σ-*-const v (Σ w)))
                                (sym (zipWith-replicate _*_ (Σ v) (Σ w)))
    ; plus-sum = λ v w → trans (cong (replicate n) (Σ-+ v w)) (sym (zipWith-replicate _+_ (Σ v) (Σ w)))
    ; nz-exp = nz-exp n
    }
    where
      nz-exp : ∀ m (a : Vec ℝ m) → All (_≢ 0#) (replicate m (Σ (map exp a)))
      nz-exp ℕ.zero [] = []
      nz-exp (ℕ.suc m) a = all-replicate (ℕ.suc m) (pos-nz _ (Σ-pos (map exp a) (all-exp a)))

  -- so the derivative of softmax sums to zero on vectors of reals
  smd-zero : ∀ n f df → Theorem.smd (vec n) f df ≡ replicate n 0#
  smd-zero n = Theorem.smd-zero (vec n)

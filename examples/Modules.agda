{-# OPTIONS --allow-exec #-}
-- Symbols that are not top-level postulates: record fields, module
-- parameters, lemmas of applied modules, local variables, and functions
-- whose arguments include types and functions (see split-app in Problem);
-- and hints whose types are definitions.
module Modules where

open import Relation.Binary.PropositionalEquality
open import Function using (_∘_)
open import Vampire


------------------------------------------------------------------------
-- 1. Module parameters: the symbols and the hints are variables
--    (var 4 [x , y] etc.)

module Params (V : Set) (ze : V) (_+_ : V → V → V) (-_ : V → V)
              (assoc : ∀ x y z → (x + y) + z ≡ x + (y + z))
              (neutl : ∀ x → ze + x ≡ x)
              (negl : ∀ x → (- x) + x ≡ ze) where

  neg-neg : ∀ x → - (- x) ≡ x
  neg-neg = by-vampire (neutl ∷ negl ∷ assoc ∷ [])

  -- hints can be a list defined once and reused
  group : Hints
  group = neutl ∷ negl ∷ assoc ∷ []

  neutr : ∀ x → x + ze ≡ x
  neutr = by-vampire group

  -- inside the module, its own definitions appear without the
  -- parameters (def _-_ [x , y]), and getType agrees
  postulate
    _-_ : V → V → V
    minus : ∀ x y → x - y ≡ x + (- y)

  ze-minus : ∀ x → ze - x ≡ - x
  ze-minus = by-vampire (minus ∷ neutl ∷ [])


------------------------------------------------------------------------
-- 2. Record fields: Grp._∙_ G x y has the visible argument G, which
--    is a parameter because the rest of the type depends on it

record Grp : Set₁ where
  infixl 6 _∙_
  field
    V : Set
    ze : V
    _∙_ : V → V → V
    inv : V → V
    assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    neutl : ∀ x → ze ∙ x ≡ x
    invl : ∀ x → inv x ∙ x ≡ ze

module Record (G : Grp) where
  open Grp G

  -- everything here is closed, but inv ze is inv applied to ze
  inv-ze : inv ze ≡ ze
  inv-ze = by-vampire (neutl ∷ invl ∷ assoc ∷ [])

  neutr : ∀ x → x ∙ ze ≡ x
  neutr = by-vampire (neutl ∷ invl ∷ assoc ∷ [])

  -- 3. A lemma of an applied module: Params.neg-neg (V G) (ze G) …,
  --    whose visible arguments are types, functions and proofs
  open Params V ze _∙_ inv assoc neutl invl using (neg-neg)

  inv-inj : ∀ x y → inv x ≡ inv y → x ≡ y
  inv-inj = by-vampire (neg-neg ∷ [])

  -- 4. Local variables: x and y are constants, e is a hint
  comm-ze : ∀ x y → x ∙ y ≡ ze → y ∙ x ≡ ze
  comm-ze x y e = by-vampire (e ∷ neutl ∷ invl ∷ assoc ∷ [])


------------------------------------------------------------------------
-- 5. Functions and implicit arguments as parameters:
--    map {A} {B} f xs  is a unary symbol over List A with key  map {A} {B} f,
--    so  map f, map g  and  map (f ∘ g)  are three different symbols

module Lists (V : Set) (f g : V → V) where
  open import Data.List using (List; map)
  open import Data.List.Properties using (map-∘)

  map-map : ∀ xs → map f (map g xs) ≡ map (f ∘ g) xs
  map-map = by-vampire (map-∘ {g = f} {f = g} ∷ [])


------------------------------------------------------------------------
-- 6. Hints whose types are definitions, as in Algebra.Definitions:
--    Commutative _*_ normalises to ∀ x y → x * y ≡ y * x

module AlgebraDefinitions where
  open import Data.Nat using (ℕ)
  import Algebra.Definitions as D

  postulate
    ℝ : Set
    _*_ : ℝ → ℝ → ℝ
    fromℕ : ℕ → ℝ

  open D {A = ℝ} _≡_

  𝟙 : ℝ
  𝟙 = fromℕ 1

  postulate
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

  *-idr : RightIdentity 𝟙 _*_
  *-idr = by-vampire (*-comm ∷ *-idl ∷ [])

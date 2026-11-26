-- Golden tests of Problem: the SMT problem that smt-problem makes of a
-- goal and its hints, for each kind of symbol and formula that Problem
-- reads.
module ProblemTests where

open import Relation.Binary.PropositionalEquality
open import Data.String as S using (String)
open import Data.Nat using (ℕ)
open import Function using (_∘_)
open import Data.List using ([]; _∷_)
-- the constructors of Hints too: Agda tells them from those of List by
-- the expected type
open import Problem using (smt-problem; Hints; []; _∷_)

-- top-level postulates
module Postulates where
  infixl 6 _+_
  postulate
    V : Set
    ze : V
    _+_ : V → V → V
    -_ : V → V
    assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
    neutl : ∀ u → ze + u ≡ u
    negl : ∀ u → (- u) + u ≡ ze

  p : String
  p = smt-problem (∀ u v → u + v ≡ v → u ≡ ze) (neutl ∷ negl ∷ assoc ∷ [])
  _ : p --smt-problem (∀ u v → u + v ≡ v → u ≡ ze) (neutl ∷ negl ∷ assoc ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
        ∷ "(declare-fun zf1 (zs0) zs0)"
        ∷ "(declare-const zf2 zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
        ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(declare-const zk1 zs0)"
        ∷ "(assert (! (= (zf0 zk0 zk1) zk1) :named zh0))"
        ∷ "(assert-not (! (= zk0 zf2) :named zg0))"
        ∷ [] )
  _ = refl

-- module parameters: the symbols and the hints are variables
module Params (V : Set) (ze : V) (_+_ : V → V → V) (-_ : V → V)
              (assoc : ∀ x y z → (x + y) + z ≡ x + (y + z))
              (neutl : ∀ x → ze + x ≡ x)
              (negl : ∀ x → (- x) + x ≡ ze) where
  _ : smt-problem (∀ x → - (- x) ≡ x) (neutl ∷ negl ∷ assoc ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
        ∷ "(declare-fun zf1 (zs0) zs0)"
        ∷ "(declare-const zf2 zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
        ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(assert-not (! (= (zf1 (zf1 zk0)) zk0) :named zg0))"
        ∷ [] )
  _ = refl

  postulate
    neg-neg : ∀ x → - (- x) ≡ x

-- record fields: G is visible, but a parameter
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

  -- inv ze is inv applied to ze, although both are closed
  _ : smt-problem (inv ze ≡ ze) (neutl ∷ invl ∷ assoc ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
        ∷ "(declare-fun zf1 (zs0) zs0)"
        ∷ "(declare-const zf2 zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf2 zb0) zb0)) :named za0))"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf1 zb0) zb0) zf2)) :named za1))"
        ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0) (zb2 zs0)) (= (zf0 (zf0 zb0 zb1) zb2) (zf0 zb0 (zf0 zb1 zb2)))) :named za2))"
        ∷ "(assert-not (! (= (zf1 zf2) zf2) :named zg0))"
        ∷ [] )
  _ = refl

  -- local variables are constants, local hypotheses are hints
  _ : ∀ x y (e : x ∙ y ≡ ze) → smt-problem (y ∙ x ≡ ze) (e ∷ neutl ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0 zs0) zs0)"
        ∷ "(declare-const zf1 zs0)"
        ∷ "(declare-const zf2 zs0)"
        ∷ "(declare-const zf3 zs0)"
        ∷ "(assert (! (= (zf0 zf2 zf3) zf1) :named za0))"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zf1 zb0) zb0)) :named za1))"
        ∷ "(assert-not (! (= (zf0 zf3 zf2) zf1) :named zg0))"
        ∷ [] )
  _ = λ x y e → refl

  -- a lemma of an applied module: Params.neg-neg (V G) (ze G) …
  open Params V ze _∙_ inv assoc neutl invl using (neg-neg)

  _ : smt-problem (∀ x y → inv x ≡ inv y → x ≡ y) (neg-neg ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0) zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf0 zb0)) zb0)) :named za0))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(declare-const zk1 zs0)"
        ∷ "(assert (! (= (zf0 zk0) (zf0 zk1)) :named zh0))"
        ∷ "(assert-not (! (= zk0 zk1) :named zg0))"
        ∷ [] )
  _ = refl

-- a phantom parameter before a forced one is a parameter too
module X (A : ℕ) (B : Set) where
  postulate
    h : B → B
    hh : ∀ x → h (h x) ≡ x

module Phantom (V : Set) where
  open X 3 V

  _ : smt-problem (∀ x → h (h (h x)) ≡ h x) (hh ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0) zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 (zf0 zb0)) zb0)) :named za0))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(assert-not (! (= (zf0 (zf0 (zf0 zk0))) (zf0 zk0)) :named zg0))"
        ∷ [] )
  _ = refl

-- map f, map g and map (f ∘ g) are three unary symbols
module Lists (V : Set) (f g : V → V) where
  open import Data.List using (map)
  open import Data.List.Properties using (map-∘)

  _ : smt-problem (∀ xs → map f (map g xs) ≡ map (f ∘ g) xs) (map-∘ {g = f} {f = g} ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0) zs0)"
        ∷ "(declare-fun zf1 (zs0) zs0)"
        ∷ "(declare-fun zf2 (zs0) zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (= (zf0 zb0) (zf1 (zf2 zb0)))) :named za0))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(assert-not (! (= (zf1 (zf2 zk0)) (zf0 zk0)) :named zg0))"
        ∷ [] )
  _ = refl

-- a predicate (into Set) is a function into Bool; as a premise its
-- binder is a hypothesis, and it may be the conclusion
module Predicates where
  postulate
    V : Set
    one : V
    _*_ : V → V → V
    inv : V → V
    NonZero : V → Set
    *-linv : ∀ v → NonZero v → inv v * v ≡ one
    nz-* : ∀ v w → NonZero v → NonZero w → NonZero (v * w)

  _ : smt-problem (∀ x → NonZero x → NonZero (x * x)) (*-linv ∷ nz-* ∷ [])
      ≡ S.intersperse "\n"
        ( "(declare-sort zs0 0)"
        ∷ "(declare-fun zf0 (zs0) Bool)"
        ∷ "(declare-fun zf1 (zs0 zs0) zs0)"
        ∷ "(declare-fun zf2 (zs0) zs0)"
        ∷ "(declare-const zf3 zs0)"
        ∷ "(assert (! (forall ((zb0 zs0)) (or (not (zf0 zb0)) (= (zf1 (zf2 zb0) zb0) zf3))) :named za0))"
        ∷ "(assert (! (forall ((zb0 zs0) (zb1 zs0)) (or (not (zf0 zb0)) (not (zf0 zb1)) (zf0 (zf1 zb0 zb1)))) :named za1))"
        ∷ "(declare-const zk0 zs0)"
        ∷ "(assert (! (zf0 zk0) :named zh0))"
        ∷ "(assert-not (! (zf0 (zf1 zk0 zk0)) :named zg0))"
        ∷ [] )
  _ = refl

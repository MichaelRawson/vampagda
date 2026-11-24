module VampireProofs.ComplexKept.Construction.+ᶜ-inv where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (za0 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za2 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za3 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za4 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za6 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za7 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (zk0 : zs1) → (zf6 (zf3 (zf5 (zf7 zk0)) (zf7 zk0)) (zf3 (zf5 (zf8 zk0)) (zf8 zk0))) ≡ (zf6 (zf4 zf0) (zf4 zf0))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 za0 za1 za2 za3 za4 za5 za6 za7 zk0 = Proof.f28
    (λ g → g)  -- f10
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 x1 h0 → h0 (za1 x0 x1))  -- f2
  where
  module Proof {R : Set}
      (f10 : zf6 (zf3 (zf5 (zf7 zk0)) (zf7 zk0)) (zf3 (zf5 (zf8 zk0)) (zf8 zk0)) ≡ zf6 (zf4 zf0) (zf4 zf0) → R)
      (f4 : (x0 : zs0) → (zf3 (zf5 x0) x0 ≡ zf4 zf0 → R) → R)
      (f2 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R)
    where
    f18 : (x0 : zs0) → (zf4 zf0 ≡ zf3 (zf5 x0) x0 → R) → R
    f18 = λ x0 x1 → f4 x0 (λ x2 → x1 (sym x2))
    f28 : R
    f28 = f18 (zf8 zk0) (λ x0 → f2 (zf5 (zf7 zk0)) (zf7 zk0) (λ x1 → f18 (zf7 zk0) (λ x2 → f2 (zf5 (zf7 zk0)) (zf7 zk0) (λ x3 → let x8 : zf6 (zf4 zf0) (zf4 zf0) ≡ zf6 (zf3 (zf5 (zf7 zk0)) (zf7 zk0)) (zf3 (zf5 (zf8 zk0)) (zf8 zk0)) ; x8 = trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x4 → zf6 x4 (zf4 zf0)) (trans {A = zs0} x2 x3)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x6 → zf6 x6 (zf4 zf0)) (sym {A = zs0} x1)) (cong {A = zs0} {B = zs1} (λ x7 → zf6 (zf3 (zf5 (zf7 zk0)) (zf7 zk0)) x7) x0))) in f10 (sym x8)))))

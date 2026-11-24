module VampireProofs.ComplexKept.Construction.*ᶜ-idl where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (za0 : ∀ (zb0 : zs1) → zb0 ≡ (zf6 (zf7 zb0) (zf8 zb0))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za2 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za3 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za4 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za6 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za7 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (zk0 : zs1) → (zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0)))) ≡ zk0
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 za0 za1 za2 za3 za4 za5 za6 za7 za8 zk0 = Proof.f7892
    (λ x0 x1 x2 h0 → h0 (za1 x0 x1 x2))  -- f2
    (λ x0 h0 → h0 (za4 x0))  -- f5
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 x1 h0 → h0 (za2 x0 x1))  -- f3
    (λ x0 x1 x2 h0 → h0 (za8 x0 x1 x2))  -- f9
    (λ x0 x1 h0 → h0 (za6 x0 x1))  -- f7
    (λ x0 h0 → h0 (za7 x0))  -- f8
    (λ x0 h0 → h0 (za0 x0))  -- f1
    (λ g → g)  -- f11
  where
  module Proof {R : Set}
      (f2 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 (zf3 x0 x1) x2 ≡ zf3 x0 (zf3 x1 x2) → R) → R)
      (f5 : (x0 : zs0) → (zf3 (zf5 x0) x0 ≡ zf4 zf0 → R) → R)
      (f4 : (x0 : zs0) → (zf3 (zf4 zf0) x0 ≡ x0 → R) → R)
      (f3 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R)
      (f9 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 x0 (zf3 x1 x2) ≡ zf3 (zf2 x0 x1) (zf2 x0 x2) → R) → R)
      (f7 : (x0 : zs0) → (x1 : zs0) → (zf2 x0 x1 ≡ zf2 x1 x0 → R) → R)
      (f8 : (x0 : zs0) → (zf2 (zf4 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f1 : (x0 : zs1) → (x0 ≡ zf6 (zf7 x0) (zf8 x0) → R) → R)
      (f11 : zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0))) ≡ zk0 → R)
    where
    sP1 : zs1 → Set
    sP1 = λ x0 → x0 ≡ zk0 → R
    sF3 : zs0
    sF3 = zf4 (zf1 zf0)
    sF4 : zs0
    sF4 = zf7 zk0
    sF5 : zs0
    sF5 = zf2 sF3 sF4
    sF6 : zs0
    sF6 = zf4 zf0
    sF7 : zs0
    sF7 = zf8 zk0
    sF8 : zs0
    sF8 = zf2 sF6 sF7
    sF9 : zs0
    sF9 = zf5 sF8
    sF10 : zs0
    sF10 = zf3 sF5 sF9
    sF11 : zs0
    sF11 = zf2 sF3 sF7
    sF12 : zs0
    sF12 = zf2 sF6 sF4
    sF13 : zs0
    sF13 = zf3 sF11 sF12
    sF14 : zs1
    sF14 = zf6 sF10 sF13
    f17 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 x0 (zf3 x1 x2) ≡ zf3 (zf3 x0 x1) x2 → R) → R
    f17 = λ x0 x1 x2 x3 → f2 x0 x1 x2 (λ x4 → x3 (sym x4))
    f206 : (x0 : zs0) → (x1 : zs0) → (zf3 (zf5 x0) (zf3 x0 x1) ≡ x1 → R) → R
    f206 = λ x0 x1 x3 → f17 (zf5 x0) x0 x1 (λ x4 → f5 x0 (λ x5 → f4 x1 (λ x6 → x3 (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf3 x8 x1) x5) x6)))))
    f260 : (x0 : zs0) → (x1 : zs0) → (zf3 (zf5 x1) (zf3 x0 x1) ≡ x0 → R) → R
    f260 = λ x0 x1 x3 → f206 x1 x0 (λ x4 → f3 x1 x0 (λ x5 → x3 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x6 → zf3 (zf5 x1) x6) (sym {A = zs0} x5)) x4)))
    f24 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 (zf2 x0 x1) (zf2 x0 x2) ≡ zf2 x0 (zf3 x1 x2) → R) → R
    f24 = λ x0 x1 x2 x3 → f9 x0 x1 x2 (λ x4 → x3 (sym x4))
    f94 : (sF4 ≡ sF5 → R) → R
    f94 = λ x1 → f8 sF4 (λ x2 → x1 (sym x2))
    f278 : (x0 : zs0) → (x1 : zs0) → (zf3 (zf3 x0 x1) (zf5 x0) ≡ x1 → R) → R
    f278 = λ x0 x1 x3 → f206 x0 x1 (λ x4 → f3 (zf5 x0) (zf3 x0 x1) (λ x5 → x3 (trans {A = zs0} (sym {A = zs0} x5) x4)))
    f95 : (sF7 ≡ sF11 → R) → R
    f95 = λ x1 → f8 sF7 (λ x2 → x1 (sym x2))
    f73 : (x0 : zs0) → (sF6 ≡ zf3 x0 (zf5 x0) → R) → R
    f73 = λ x0 x2 → f5 x0 (λ x3 → f3 (zf5 x0) x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x3) x4)))
    f6081 : (sF6 ≡ sF9 → R) → R
    f6081 = λ x1 → f278 (zf3 sF8 (zf2 sF11 sF3)) (zf5 sF8) (λ x2 → f278 sF8 (zf2 sF11 sF3) (λ x3 → f24 sF7 sF6 sF3 (λ x4 → f7 sF7 sF6 (λ x5 → f95 (λ x6 → f4 sF3 (λ x7 → f73 (zf2 sF11 sF3) (λ x8 → x1 (trans {A = zs0} x8 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x10 → zf3 (zf2 sF11 sF3) (zf5 x10)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x11 → zf2 sF11 x11) (sym {A = zs0} x7)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x12 → zf2 x12 (zf3 sF6 sF3)) (sym {A = zs0} x6)) (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x13 → zf3 x13 (zf2 sF7 sF3)) x5) (cong {A = zs0} {B = zs0} (λ x12 → zf3 sF8 (zf2 x12 sF3)) x6)))))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x14 → zf3 x14 (zf5 (zf3 sF8 (zf2 sF11 sF3)))) (sym {A = zs0} x3)) x2))))))))))
    f63 : (x0 : zs0) → (zf3 x0 sF6 ≡ x0 → R) → R
    f63 = λ x0 x2 → f3 x0 sF6 (λ x3 → f4 x0 (λ x4 → x2 (trans {A = zs0} x3 x4)))
    f205 : (x0 : zs0) → (zf3 sF8 (zf3 sF9 x0) ≡ x0 → R) → R
    f205 = λ x0 x2 → f17 sF8 sF9 x0 (λ x3 → f5 sF8 (λ x4 → f3 sF9 sF8 (λ x5 → f4 x0 (λ x6 → x2 (trans {A = zs0} x3 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf3 x8 x0) (trans {A = zs0} (sym {A = zs0} x5) x4)) x6))))))
    f7892 : R
    f7892 = f260 sF13 sF12 (λ x0 → f3 (zf5 sF12) (zf3 sF13 sF12) (λ x1 → f17 sF11 sF12 sF12 (λ x2 → f24 sF4 sF6 sF6 (λ x3 → f7 sF6 sF4 (λ x4 → f94 (λ x5 → f4 sF6 (λ x6 → f7 sF6 sF4 (λ x7 → f94 (λ x8 → f260 sF11 sF12 (λ x9 → f3 (zf5 sF12) sF13 (λ x10 → f4 sF10 (λ x11 → f6081 (λ x12 → f5 sF6 (λ x13 → f63 (zf5 sF6) (λ x14 → f6081 (λ x15 → f205 (zf5 sF9) (λ x16 → f73 sF9 (λ x17 → f63 sF8 (λ x18 → f205 sF5 (λ x19 → f3 sF9 sF5 (λ x20 → f1 zk0 (λ x21 → f95 (λ x22 → f94 (λ x23 → (subst (λ x24 → sP1 x24 → R) (trans {A = zs1} x21 (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x27 → zf6 sF4 x27) x22) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x26 → zf6 x26 sF11) x23) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x28 → zf6 x28 sF11) (trans {A = zs0} (sym {A = zs0} x19) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x30 → zf3 sF8 x30) x20) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x31 → zf3 x31 sF10) (trans {A = zs0} (sym {A = zs0} x18) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x34 → zf3 sF8 x34) x17) (trans {A = zs0} x16 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x35 → zf5 x35) (sym {A = zs0} x15)) (trans {A = zs0} (sym {A = zs0} x14) (trans {A = zs0} x13 x15))))))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x37 → zf3 x37 sF10) (sym {A = zs0} x12)) x11))))) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x38 → zf6 sF10 x38) (trans {A = zs0} (sym {A = zs0} x9) (trans {A = zs0} x10 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x41 → zf3 x41 (zf5 sF12)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x42 → zf3 sF11 x42) (trans {A = zs0} x7 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x44 → zf2 x44 sF6) x8) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x45 → zf2 sF5 x45) (sym {A = zs0} x6)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x46 → zf2 x46 (zf3 sF6 sF6)) (sym {A = zs0} x5)) (trans {A = zs0} (sym {A = zs0} x3) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x47 → zf3 x47 (zf2 sF4 sF6)) (sym {A = zs0} x4)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x46 → zf3 sF12 (zf2 x46 sF6)) x5) (cong {A = zs0} {B = zs0} (λ x43 → zf3 sF12 x43) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x44 → zf2 x44 sF6) (sym {A = zs0} x8)) (sym {A = zs0} x7))))))))))) x2)) (trans {A = zs0} (sym {A = zs0} x1) x0))))) refl))))) (λ x49 → x49 refl)) f11))))))))))))))))))))))))

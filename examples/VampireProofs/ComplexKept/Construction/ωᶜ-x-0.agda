module VampireProofs.ComplexKept.Construction.ωᶜ-x-0 where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs2 → zs2 → zs2) → (zf3 : zs2 → zs2 → zs2) → (zf4 : zs0 → zs0) → (zf5 : zs0 → zs0 → zs0) → (zf6 : zs0 → zs0 → zs0) → (zf7 : zs0 → zs0) → (zf8 : zs0 → zs0) → (zf9 : zs2 → zs0) → (zf10 : zs0) → (zf11 : zs2 → zs0) → (zf12 : zs0 → zs0 → zs1) → (za0 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf5 (zf5 zb0 zb1) zb2) ≡ (zf5 zb0 (zf5 zb1 zb2))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf5 zb0 zb1) ≡ (zf5 zb1 zb0)) → (za2 : ∀ (zb0 : zs0) → (zf5 (zf9 zf0) zb0) ≡ zb0) → (za3 : ∀ (zb0 : zs0) → (zf5 (zf7 zb0) zb0) ≡ (zf9 zf0)) → (za4 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 (zf6 zb0 zb1) zb2) ≡ (zf6 zb0 (zf6 zb1 zb2))) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf6 zb0 zb1) ≡ (zf6 zb1 zb0)) → (za6 : ∀ (zb0 : zs0) → (zf6 (zf9 (zf1 zf0)) zb0) ≡ zb0) → (za7 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 zb0 (zf5 zb1 zb2)) ≡ (zf5 (zf6 zb0 zb1) (zf6 zb0 zb2))) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 (zf5 zb1 zb2) zb0) ≡ (zf5 (zf6 zb1 zb0) (zf6 zb2 zb0))) → (za9 : ∀ (zb0 : zs2) (zb1 : zs2) → ((zf9 zb0) ≡ (zf9 zb1) → zb0 ≡ zb1)) → (za10 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf3 zb0 zb1)) ≡ (zf5 (zf9 zb0) (zf9 zb1))) → (za11 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf2 zb0 zb1)) ≡ (zf6 (zf9 zb0) (zf9 zb1))) → (za12 : ∀ (zb0 : zs2) → (zf6 (zf9 (zf1 zb0)) (zf11 zb0)) ≡ (zf9 (zf1 zf0))) → (za13 : ∀ (zb0 : zs0) → (zf8 (zf7 zb0)) ≡ (zf7 (zf8 zb0))) → (za14 : ∀ (zb0 : zs0) → (zf4 (zf7 zb0)) ≡ (zf4 zb0)) → (za15 : ∀ (zb0 : zs2) → (zf8 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zb0))) ≡ (zf9 zf0)) → (za16 : ∀ (zb0 : zs2) → (zf4 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zb0))) ≡ (zf9 (zf1 zf0))) → (za17 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf8 (zf5 zb0 zb1)) ≡ (zf5 (zf6 (zf8 zb0) (zf4 zb1)) (zf6 (zf4 zb0) (zf8 zb1)))) → (za18 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf4 (zf5 zb0 zb1)) ≡ (zf5 (zf6 (zf4 zb0) (zf4 zb1)) (zf7 (zf6 (zf8 zb0) (zf8 zb1))))) → (za19 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (za20 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za21 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za22 : ∀ (zb0 : zs2) → (zf2 zb0 (zf1 zf0)) ≡ zb0) → (za23 : ∀ (zb0 : zs2) → (zf2 zf0 zb0) ≡ zf0) → (za24 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf2 (zf1 zb0) zb1) ≡ (zf3 zb1 (zf2 zb0 zb1))) → (za25 : ∀ (zb0 : zs2) → (zf3 zf0 zb0) ≡ zb0) → (za26 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf3 (zf1 zb0) zb1) ≡ (zf1 (zf3 zb0 zb1))) → (zk0 : zs2) → (zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0))))) ≡ (zf12 (zf9 (zf1 zf0)) (zf9 zf0))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 zf9 zf10 zf11 zf12 za0 za1 za2 za3 za4 za5 za6 za7 za8 za9 za10 za11 za12 za13 za14 za15 za16 za17 za18 za19 za20 za21 za22 za23 za24 za25 za26 zk0 = Proof.f1621
    (λ g → g)  -- f29
    (λ x0 h0 → h0 (za13 x0))  -- f14
    (λ x0 x1 h0 → h0 (za5 x0 x1))  -- f6
    (λ x0 h0 → h0 (za14 x0))  -- f15
    (λ x0 x1 x2 h0 → h0 (za4 x0 x1 x2))  -- f5
    (λ x0 x1 x2 h0 → h0 (za0 x0 x1 x2))  -- f1
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 x1 h0 → h0 (za1 x0 x1))  -- f2
    (λ x0 h0 → h0 (za2 x0))  -- f3
    (λ x0 x1 x2 h0 → h0 (za8 x0 x1 x2))  -- f9
    (λ x0 h0 → h0 (za6 x0))  -- f7
    (λ x0 h0 → h0 (za15 x0))  -- f16
    (λ x0 h0 → h0 (za16 x0))  -- f17
  where
  module Proof {R : Set}
      (f29 : zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) ≡ zf12 (zf9 (zf1 zf0)) (zf9 zf0) → R)
      (f14 : (x0 : zs0) → (zf8 (zf7 x0) ≡ zf7 (zf8 x0) → R) → R)
      (f6 : (x0 : zs0) → (x1 : zs0) → (zf6 x0 x1 ≡ zf6 x1 x0 → R) → R)
      (f15 : (x0 : zs0) → (zf4 (zf7 x0) ≡ zf4 x0 → R) → R)
      (f5 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 (zf6 x0 x1) x2 ≡ zf6 x0 (zf6 x1 x2) → R) → R)
      (f1 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf5 (zf5 x0 x1) x2 ≡ zf5 x0 (zf5 x1 x2) → R) → R)
      (f4 : (x0 : zs0) → (zf5 (zf7 x0) x0 ≡ zf9 zf0 → R) → R)
      (f2 : (x0 : zs0) → (x1 : zs0) → (zf5 x0 x1 ≡ zf5 x1 x0 → R) → R)
      (f3 : (x0 : zs0) → (zf5 (zf9 zf0) x0 ≡ x0 → R) → R)
      (f9 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 (zf5 x1 x2) x0 ≡ zf5 (zf6 x1 x0) (zf6 x2 x0) → R) → R)
      (f7 : (x0 : zs0) → (zf6 (zf9 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f16 : (x0 : zs2) → (zf8 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 x0)) ≡ zf9 zf0 → R) → R)
      (f17 : (x0 : zs2) → (zf4 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 x0)) ≡ zf9 (zf1 zf0) → R) → R)
    where
    f41 : (x0 : zs0) → (zf7 (zf8 x0) ≡ zf8 (zf7 x0) → R) → R
    f41 = λ x0 x1 → f14 x0 (λ x2 → x1 (sym x2))
    f40 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 x0 (zf6 x1 x2) ≡ zf6 (zf6 x0 x1) x2 → R) → R
    f40 = λ x0 x1 x2 x3 → f5 x0 x1 x2 (λ x4 → x3 (sym x4))
    f448 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 x0 (zf6 x1 x2) ≡ zf6 x1 (zf6 x0 x2) → R) → R
    f448 = λ x0 x1 x2 x4 → f40 x0 x1 x2 (λ x5 → f40 x1 x0 x2 (λ x6 → f6 x1 x0 (λ x7 → x4 (trans {A = zs0} x5 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x9 → zf6 x9 x2) (sym {A = zs0} x7)) (sym {A = zs0} x6))))))
    f98 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 x0 (zf6 x1 x2) ≡ zf6 x2 (zf6 x0 x1) → R) → R
    f98 = λ x0 x1 x2 x4 → f6 (zf6 x0 x1) x2 (λ x5 → f40 x0 x1 x2 (λ x6 → x4 (trans {A = zs0} x6 x5)))
    f53 : (x0 : zs0) → (zf9 zf0 ≡ zf5 x0 (zf7 x0) → R) → R
    f53 = λ x0 x2 → f4 x0 (λ x3 → f2 (zf7 x0) x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x3) x4)))
    f119 : (x0 : zs0) → (x1 : zs0) → (zf5 x0 (zf5 (zf7 x0) x1) ≡ x1 → R) → R
    f119 = λ x0 x1 x3 → f1 x0 (zf7 x0) x1 (λ x4 → f53 x0 (λ x5 → f3 x1 (λ x6 → x3 (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf5 x8 x1) (sym {A = zs0} x5)) x6)))))
    f1015 : (x0 : zs0) → (zf9 zf0 ≡ zf6 (zf9 zf0) (zf7 x0) → R) → R
    f1015 = λ x0 x2 → f119 x0 (zf6 (zf9 zf0) (zf7 x0)) (λ x3 → f9 (zf7 x0) (zf9 zf0) (zf9 (zf1 zf0)) (λ x4 → f3 (zf9 (zf1 zf0)) (λ x5 → f7 (zf7 x0) (λ x6 → f2 (zf6 (zf9 zf0) (zf7 x0)) (zf7 x0) (λ x7 → f53 x0 (λ x8 → x2 (trans {A = zs0} x8 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x10 → zf5 x0 x10) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x13 → zf6 x13 (zf7 x0)) (sym {A = zs0} x5)) (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x12 → zf5 (zf6 (zf9 zf0) (zf7 x0)) x12) x6) x7))))) x3))))))))
    f1250 : (x0 : zs0) → (zf9 zf0 ≡ zf6 (zf9 zf0) x0 → R) → R
    f1250 = λ x0 x2 → f1015 (zf7 x0) (λ x3 → f119 x0 (zf7 (zf7 x0)) (λ x4 → f53 (zf7 x0) (λ x5 → f3 x0 (λ x6 → f2 (zf9 zf0) x0 (λ x7 → x2 (trans {A = zs0} x3 (cong {A = zs0} {B = zs0} (λ x8 → zf6 (zf9 zf0) x8) (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x11 → zf5 x0 x11) (sym {A = zs0} x5)) (trans {A = zs0} (sym {A = zs0} x7) x6))))))))))
    f1296 : (x0 : zs0) → (zf9 zf0 ≡ zf6 x0 (zf9 zf0) → R) → R
    f1296 = λ x0 x2 → f98 (zf9 zf0) (zf7 x0) x0 (λ x3 → f1015 x0 (λ x4 → f1250 (zf6 (zf7 x0) x0) (λ x5 → x2 (trans {A = zs0} x5 (trans {A = zs0} x3 (cong {A = zs0} {B = zs0} (λ x7 → zf6 x0 x7) (sym {A = zs0} x4)))))))
    f1621 : R
    f1621 = f41 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)) (λ x0 → f6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0) (λ x1 → f6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0) (λ x2 → f6 (zf9 (zf1 (zf1 zf0))) zf10 (λ x3 → f15 (zf6 (zf11 zk0) (zf6 (zf9 zf0) (zf6 zf10 (zf9 (zf1 (zf1 zf0)))))) (λ x4 → f448 (zf9 zf0) zf10 (zf9 (zf1 (zf1 zf0))) (λ x5 → f448 (zf11 zk0) zf10 (zf6 (zf9 zf0) (zf9 (zf1 (zf1 zf0)))) (λ x6 → f98 (zf11 zk0) (zf9 zf0) (zf9 (zf1 (zf1 zf0))) (λ x7 → f98 (zf9 (zf1 (zf1 zf0))) (zf11 zk0) (zf9 zf0) (λ x8 → f1250 (zf6 (zf9 (zf1 (zf1 zf0))) (zf11 zk0)) (λ x9 → f1296 zf10 (λ x10 → f41 (zf9 zf0) (λ x11 → f3 (zf7 (zf9 zf0)) (λ x12 → f53 (zf9 zf0) (λ x13 → f16 zf0 (λ x14 → f40 (zf9 (zf1 (zf1 zf0))) zf10 (zf9 zf0) (λ x15 → f448 (zf9 (zf1 (zf1 zf0))) zf10 (zf9 zf0) (λ x16 → f1296 (zf9 (zf1 (zf1 zf0))) (λ x17 → f1296 zf10 (λ x18 → f17 zf0 (λ x19 → f40 (zf9 (zf1 (zf1 zf0))) zf10 (zf9 zf0) (λ x20 → f448 (zf9 (zf1 (zf1 zf0))) zf10 (zf9 zf0) (λ x21 → f1296 (zf9 (zf1 (zf1 zf0))) (λ x22 → f1296 zf10 (λ x23 → let x48 : zf12 (zf9 (zf1 zf0)) (zf9 zf0) ≡ zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) ; x48 = trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x24 → zf12 x24 (zf9 zf0)) (trans {A = zs0} (sym {A = zs0} x19) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x28 → zf4 x28) (sym {A = zs0} x20)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x27 → zf4 x27) x21) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x26 → zf4 (zf6 zf10 x26)) (sym {A = zs0} x22)) (cong {A = zs0} {B = zs0} (λ x25 → zf4 x25) (sym {A = zs0} x23))))))) (trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x29 → zf12 (zf4 (zf9 zf0)) x29) (trans {A = zs0} (sym {A = zs0} x14) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x33 → zf8 x33) (sym {A = zs0} x15)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x32 → zf8 x32) x16) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x31 → zf8 (zf6 zf10 x31)) (sym {A = zs0} x17)) (cong {A = zs0} {B = zs0} (λ x30 → zf8 x30) (sym {A = zs0} x18))))))) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x34 → zf12 (zf4 (zf9 zf0)) x34) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x35 → zf8 x35) (trans {A = zs0} x13 x12)) (sym {A = zs0} x11))) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x37 → zf12 (zf4 x37) (zf7 (zf8 x37))) x10) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x38 → zf12 (zf4 (zf6 zf10 x38)) (zf7 (zf8 (zf6 zf10 x38)))) x9) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x39 → zf12 (zf4 (zf6 zf10 x39)) (zf7 (zf8 (zf6 zf10 x39)))) (sym {A = zs0} x8)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x40 → zf12 (zf4 (zf6 zf10 x40)) (zf7 (zf8 (zf6 zf10 x40)))) (sym {A = zs0} x7)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x41 → zf12 (zf4 x41) (zf7 (zf8 x41))) (sym {A = zs0} x6)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x42 → zf12 (zf4 (zf6 (zf11 zk0) x42)) (zf7 (zf8 (zf6 (zf11 zk0) x42)))) (sym {A = zs0} x5)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x43 → zf12 x43 (zf7 (zf8 (zf6 (zf11 zk0) (zf6 (zf9 zf0) (zf6 zf10 (zf9 (zf1 (zf1 zf0))))))))) (sym {A = zs0} x4)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x44 → zf12 (zf4 (zf7 (zf6 (zf11 zk0) (zf6 (zf9 zf0) x44)))) (zf7 (zf8 (zf6 (zf11 zk0) (zf6 (zf9 zf0) x44))))) (sym {A = zs0} x3)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x45 → zf12 (zf4 (zf7 (zf6 (zf11 zk0) x45))) (zf7 (zf8 (zf6 (zf11 zk0) x45)))) (sym {A = zs0} x2)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x46 → zf12 (zf4 (zf7 x46)) (zf7 (zf8 x46))) (sym {A = zs0} x1)) (cong {A = zs0} {B = zs1} (λ x47 → zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zf0)) (zf11 zk0)))) x47) x0)))))))))))))) in f29 (sym x48)))))))))))))))))))))))))

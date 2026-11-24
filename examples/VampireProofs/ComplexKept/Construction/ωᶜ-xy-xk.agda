module VampireProofs.ComplexKept.Construction.ωᶜ-xy-xk where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs2 → zs2 → zs2) → (zf3 : zs2 → zs2 → zs2) → (zf4 : zs0 → zs0) → (zf5 : zs0 → zs0 → zs0) → (zf6 : zs0 → zs0 → zs0) → (zf7 : zs0 → zs0) → (zf8 : zs0 → zs0) → (zf9 : zs2 → zs0) → (zf10 : zs0) → (zf11 : zs2 → zs0) → (zf12 : zs0 → zs0 → zs1) → (za0 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf5 (zf5 zb0 zb1) zb2) ≡ (zf5 zb0 (zf5 zb1 zb2))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf5 zb0 zb1) ≡ (zf5 zb1 zb0)) → (za2 : ∀ (zb0 : zs0) → (zf5 (zf9 zf0) zb0) ≡ zb0) → (za3 : ∀ (zb0 : zs0) → (zf5 (zf7 zb0) zb0) ≡ (zf9 zf0)) → (za4 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 (zf6 zb0 zb1) zb2) ≡ (zf6 zb0 (zf6 zb1 zb2))) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf6 zb0 zb1) ≡ (zf6 zb1 zb0)) → (za6 : ∀ (zb0 : zs0) → (zf6 (zf9 (zf1 zf0)) zb0) ≡ zb0) → (za7 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 zb0 (zf5 zb1 zb2)) ≡ (zf5 (zf6 zb0 zb1) (zf6 zb0 zb2))) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf6 (zf5 zb1 zb2) zb0) ≡ (zf5 (zf6 zb1 zb0) (zf6 zb2 zb0))) → (za9 : ∀ (zb0 : zs2) (zb1 : zs2) → ((zf9 zb0) ≡ (zf9 zb1) → zb0 ≡ zb1)) → (za10 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf3 zb0 zb1)) ≡ (zf5 (zf9 zb0) (zf9 zb1))) → (za11 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf2 zb0 zb1)) ≡ (zf6 (zf9 zb0) (zf9 zb1))) → (za12 : ∀ (zb0 : zs2) → (zf6 (zf9 (zf1 zb0)) (zf11 zb0)) ≡ (zf9 (zf1 zf0))) → (za13 : ∀ (zb0 : zs0) → (zf8 (zf7 zb0)) ≡ (zf7 (zf8 zb0))) → (za14 : ∀ (zb0 : zs0) → (zf4 (zf7 zb0)) ≡ (zf4 zb0)) → (za15 : ∀ (zb0 : zs2) → (zf8 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zb0))) ≡ (zf9 zf0)) → (za16 : ∀ (zb0 : zs2) → (zf4 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zb0))) ≡ (zf9 (zf1 zf0))) → (za17 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf8 (zf5 zb0 zb1)) ≡ (zf5 (zf6 (zf8 zb0) (zf4 zb1)) (zf6 (zf4 zb0) (zf8 zb1)))) → (za18 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf4 (zf5 zb0 zb1)) ≡ (zf5 (zf6 (zf4 zb0) (zf4 zb1)) (zf7 (zf6 (zf8 zb0) (zf8 zb1))))) → (za19 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (za20 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za21 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za22 : ∀ (zb0 : zs2) → (zf2 zb0 (zf1 zf0)) ≡ zb0) → (za23 : ∀ (zb0 : zs2) → (zf2 zf0 zb0) ≡ zf0) → (za24 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf2 (zf1 zb0) zb1) ≡ (zf3 zb1 (zf2 zb0 zb1))) → (za25 : ∀ (zb0 : zs2) → (zf3 zf0 zb0) ≡ zb0) → (za26 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf3 (zf1 zb0) zb1) ≡ (zf1 (zf3 zb0 zb1))) → (zk0 : zs2) → (zk1 : zs2) → (zk2 : zs2) → (zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 (zf3 zk2 (zf2 zk0 zk2)))) (zf11 (zf3 (zf3 zk0 zk1) (zf2 zk0 zk1)))))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 (zf3 zk2 (zf2 zk0 zk2)))) (zf11 (zf3 (zf3 zk0 zk1) (zf2 zk0 zk1))))))) ≡ (zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zk2)) (zf11 zk1)))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zk2)) (zf11 zk1)))))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 zf9 zf10 zf11 zf12 za0 za1 za2 za3 za4 za5 za6 za7 za8 za9 za10 za11 za12 za13 za14 za15 za16 za17 za18 za19 za20 za21 za22 za23 za24 za25 za26 zk0 zk1 zk2 = (λ {R : Set}
      (f5 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 (zf6 x0 x1) x2 ≡ zf6 x0 (zf6 x1 x2) → R) → R)
      (f13 : (x0 : zs2) → (zf6 (zf9 (zf1 x0)) (zf11 x0) ≡ zf9 (zf1 zf0) → R) → R)
      (f6 : (x0 : zs0) → (x1 : zs0) → (zf6 x0 x1 ≡ zf6 x1 x0 → R) → R)
      (f7 : (x0 : zs0) → (zf6 (zf9 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f12 : (x0 : zs2) → (x1 : zs2) → (zf9 (zf2 x0 x1) ≡ zf6 (zf9 x0) (zf9 x1) → R) → R)
      (f20 : (x0 : zs2) → (x1 : zs2) → (x2 : zs2) → (zf2 x0 (zf3 x1 x2) ≡ zf3 (zf2 x0 x1) (zf2 x0 x2) → R) → R)
      (f23 : (x0 : zs2) → (zf2 x0 (zf1 zf0) ≡ x0 → R) → R)
      (f27 : (x0 : zs2) → (x1 : zs2) → (zf3 (zf1 x0) x1 ≡ zf1 (zf3 x0 x1) → R) → R)
      (f26 : (x0 : zs2) → (zf3 zf0 x0 ≡ x0 → R) → R)
      (f25 : (x0 : zs2) → (x1 : zs2) → (zf2 (zf1 x0) x1 ≡ zf3 x1 (zf2 x0 x1) → R) → R)
      (f22 : (x0 : zs2) → (x1 : zs2) → (x2 : zs2) → (zf3 (zf3 x0 x1) x2 ≡ zf3 x0 (zf3 x1 x2) → R) → R)
      (f15 : (x0 : zs0) → (zf4 (zf7 x0) ≡ zf4 x0 → R) → R)
      (f29 : zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 (zf3 zk2 (zf2 zk0 zk2)))) (zf11 (zf3 (zf3 zk0 zk1) (zf2 zk0 zk1)))))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 (zf3 zk2 (zf2 zk0 zk2)))) (zf11 (zf3 (zf3 zk0 zk1) (zf2 zk0 zk1)))))) ≡ zf12 (zf4 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zk2)) (zf11 zk1)))) (zf8 (zf7 (zf6 (zf6 (zf6 (zf9 (zf1 (zf1 zf0))) zf10) (zf9 zk2)) (zf11 zk1)))) → R) →
  let
    sF0 : zs2
    sF0 = zf1 zf0
    sF3 : zs0
    sF3 = zf6 (zf9 (zf1 sF0)) zf10
    sF15 : zs0
    sF15 = zf6 sF3 (zf9 (zf3 zk2 (zf2 zk0 zk2)))
    sF17 : zs2
    sF17 = zf2 zk0 zk1
    sF18 : zs2
    sF18 = zf3 (zf3 zk0 zk1) sF17
    sF19 : zs0
    sF19 = zf11 sF18
    sF20 : zs0
    sF20 = zf6 sF15 sF19
    sF22 : zs0
    sF22 = zf4 (zf7 sF20)
    sF24 : zs1
    sF24 = zf12 sF22 (zf8 (zf7 sF20))
    sF4 : zs0
    sF4 = zf9 zk2
    sF5 : zs0
    sF5 = zf6 sF3 sF4
    sF6 : zs0
    sF6 = zf11 zk1
    sF7 : zs0
    sF7 = zf6 sF5 sF6
  in
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf6 x0 (zf6 x1 x2) ≡ zf6 (zf6 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f5 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f39 →
  letp {(x0 : zs2) → (zf9 (zf1 zf0) ≡ zf6 (zf9 (zf1 x0)) (zf11 x0) → R) → R} (λ x0 x1 → f13 x0 (λ x2 → x1 (sym x2))) λ f47 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf6 (zf9 x0) (zf9 x1) ≡ zf9 (zf2 x0 x1) → R) → R} (λ x0 x1 x2 → f12 x0 x1 (λ x3 → x2 (sym x3))) λ f46 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf1 (zf3 x0 x1) ≡ zf3 (zf1 x0) x1 → R) → R} (λ x0 x1 x2 → f27 x0 x1 (λ x3 → x2 (sym x3))) λ f61 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf3 x1 (zf2 x0 x1) ≡ zf2 (zf1 x0) x1 → R) → R} (λ x0 x1 x2 → f25 x0 x1 (λ x3 → x2 (sym x3))) λ f59 →
  letp {(sF7 ≡ sF20 → R) → R} (λ x1 → f39 sF19 (zf9 (zf1 sF18)) sF7 (λ x2 → f47 sF18 (λ x3 → f6 (zf9 (zf1 sF18)) sF19 (λ x4 → f7 sF7 (λ x5 → f6 (zf9 (zf1 sF18)) sF7 (λ x6 → f39 sF5 sF6 (zf9 (zf1 sF18)) (λ x7 → f39 sF6 (zf9 (zf1 zk1)) (zf9 (zf1 zk0)) (λ x8 → f47 zk1 (λ x9 → f6 (zf9 (zf1 zk1)) sF6 (λ x10 → f7 (zf9 (zf1 zk0)) (λ x11 → f6 (zf9 (zf1 zk1)) (zf9 (zf1 zk0)) (λ x12 → f46 (zf1 zk0) (zf1 zk1) (λ x13 → f20 (zf1 zk0) sF0 zk1 (λ x14 → f23 (zf1 zk0) (λ x15 → f61 zf0 zk1 (λ x16 → f26 zk1 (λ x17 → f59 zk0 zk1 (λ x18 → f61 zk0 (zf3 zk1 sF17) (λ x19 → f22 zk0 zk1 sF17 (λ x20 → f39 sF3 sF4 (zf9 (zf1 zk0)) (λ x21 → f46 (zf1 zk0) zk2 (λ x22 → f6 (zf9 (zf1 zk0)) sF4 (λ x23 → f59 zk0 zk2 (λ x24 → f6 sF19 sF15 (λ x25 → x1 (trans {A = zs0} (sym {A = zs0} x5) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x48 → zf6 x48 sF7) (trans {A = zs0} x3 x4)) (trans {A = zs0} (sym {A = zs0} x2) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x46 → zf6 sF19 x46) x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x28 → zf6 sF19 x28) (trans {A = zs0} (sym {A = zs0} x7) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x33 → zf6 sF5 x33) (trans {A = zs0} (cong {A = zs2} {B = zs0} (λ x34 → zf6 sF6 (zf9 x34)) (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x35 → zf1 x35) x20) (trans {A = zs2} x19 (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x37 → zf3 (zf1 zk0) x37) x18) (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x40 → zf3 x40 (zf2 (zf1 zk0) zk1)) (sym {A = zs2} x15)) (trans {A = zs2} (sym {A = zs2} x14) (cong {A = zs2} {B = zs2} (λ x38 → zf2 (zf1 zk0) x38) (trans {A = zs2} (sym {A = zs2} x16) (cong {A = zs2} {B = zs2} (λ x39 → zf1 x39) x17))))))))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x41 → zf6 sF6 x41) (sym {A = zs0} x13)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x42 → zf6 sF6 x42) (sym {A = zs0} x12)) (trans {A = zs0} x8 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x44 → zf6 x44 (zf9 (zf1 zk0))) (trans {A = zs0} (sym {A = zs0} x10) (sym {A = zs0} x9))) x11)))))) (trans {A = zs0} (sym {A = zs0} x21) (cong {A = zs0} {B = zs0} (λ x30 → zf6 sF3 x30) (trans {A = zs0} (sym {A = zs0} x23) (trans {A = zs0} x22 (cong {A = zs2} {B = zs0} (λ x31 → zf9 x31) (sym {A = zs2} x24))))))))) (trans {A = zs0} x25 refl))))))))))))))))))))))))))))))) λ f26626 →
  letp {(x0 : zs0) → (zf4 x0 ≡ zf4 (zf7 x0) → R) → R} (λ x0 x1 → f15 x0 (λ x2 → x1 (sym x2))) λ f49 →
  letp {R} (f26626 (λ x0 → f49 sF20 (λ x1 → f26626 (λ x2 → f49 sF7 (λ x3 → f29 (trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x7 → zf12 sF22 x7) (trans {A = zs0} refl (cong {A = zs0} {B = zs0} (λ x8 → zf8 x8) (trans {A = zs0} refl (cong {A = zs0} {B = zs0} (λ x9 → zf7 x9) (sym {A = zs0} x0)))))) (cong {A = zs0} {B = zs1} (λ x4 → zf12 x4 (zf8 (zf7 sF7))) (trans {A = zs0} (sym {A = zs0} x1) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x6 → zf4 x6) (sym {A = zs0} x2)) x3)))))))))) λ f26712 →
  f26712)
    (λ x0 x1 x2 h0 → h0 (za4 x0 x1 x2))  -- f5
    (λ x0 h0 → h0 (za12 x0))  -- f13
    (λ x0 x1 h0 → h0 (za5 x0 x1))  -- f6
    (λ x0 h0 → h0 (za6 x0))  -- f7
    (λ x0 x1 h0 → h0 (za11 x0 x1))  -- f12
    (λ x0 x1 x2 h0 → h0 (za19 x0 x1 x2))  -- f20
    (λ x0 h0 → h0 (za22 x0))  -- f23
    (λ x0 x1 h0 → h0 (za26 x0 x1))  -- f27
    (λ x0 h0 → h0 (za25 x0))  -- f26
    (λ x0 x1 h0 → h0 (za24 x0 x1))  -- f25
    (λ x0 x1 x2 h0 → h0 (za21 x0 x1 x2))  -- f22
    (λ x0 h0 → h0 (za14 x0))  -- f15
    (λ g → g)  -- f29

module VampireProofs.ComplexKept.Construction.ωᶜ-xy-xk where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf0-zf1-dist : ∀ zc0 → zf0 ≡ zf1 zc0 → ⊥) → (zf1-zf0-dist : ∀ zb0 → zf1 zb0 ≡ zf0 → ⊥) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (zf9 : zs2 → zs2 → zs2) → (zf10 : zs2 → zs2 → zs2) → (zf11 : zs0 → zs0) → (zf12 : zs0 → zs0) → (zf13 : zs0) → (zf14 : zs2 → zs0) → (za0 : ∀ (zb0 : zs2) (zb1 : zs2) → ((zf4 zb0) ≡ (zf4 zb1) → zb0 ≡ zb1)) → (za1 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf4 (zf10 zb0 zb1)) ≡ (zf3 (zf4 zb0) (zf4 zb1))) → (za2 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf4 (zf9 zb0 zb1)) ≡ (zf2 (zf4 zb0) (zf4 zb1))) → (za3 : ∀ (zb0 : zs2) → (zf2 (zf4 (zf1 zb0)) (zf14 zb0)) ≡ (zf4 (zf1 zf0))) → (za4 : ∀ (zb0 : zs0) → (zf12 (zf5 zb0)) ≡ (zf5 (zf12 zb0))) → (za5 : ∀ (zb0 : zs0) → (zf11 (zf5 zb0)) ≡ (zf11 zb0)) → (za6 : ∀ (zb0 : zs2) → (zf12 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zb0))) ≡ (zf4 zf0)) → (za7 : ∀ (zb0 : zs2) → (zf11 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zb0))) ≡ (zf4 (zf1 zf0))) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf12 (zf3 zb0 zb1)) ≡ (zf3 (zf2 (zf12 zb0) (zf11 zb1)) (zf2 (zf11 zb0) (zf12 zb1)))) → (za9 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf11 (zf3 zb0 zb1)) ≡ (zf3 (zf2 (zf11 zb0) (zf11 zb1)) (zf5 (zf2 (zf12 zb0) (zf12 zb1))))) → (za10 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf9 zb0 (zf10 zb1 zb2)) ≡ (zf10 (zf9 zb0 zb1) (zf9 zb0 zb2))) → (za11 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf10 zb0 zb1) ≡ (zf10 zb1 zb0)) → (za12 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf10 (zf10 zb0 zb1) zb2) ≡ (zf10 zb0 (zf10 zb1 zb2))) → (za13 : ∀ (zb0 : zs2) → (zf9 zb0 (zf1 zf0)) ≡ zb0) → (za14 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf3 zb1 zb2) zb0) ≡ (zf3 (zf2 zb1 zb0) (zf2 zb2 zb0))) → (za15 : ∀ (zb0 : zs1) → zb0 ≡ (zf6 (zf7 zb0) (zf8 zb0))) → (za16 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za17 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za18 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za19 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za20 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za21 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za22 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za23 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (za24 : ∀ (zb0 : zs2) → (zf9 zf0 zb0) ≡ zf0) → (za25 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf1 zb0) zb1) ≡ (zf10 zb1 (zf9 zb0 zb1))) → (za26 : ∀ (zb0 : zs2) → (zf10 zf0 zb0) ≡ zb0) → (za27 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf10 (zf1 zb0) zb1) ≡ (zf1 (zf10 zb0 zb1))) → (zk0 : zs2) → (zk1 : zs2) → (zk2 : zs2) → (zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 (zf10 zk2 (zf9 zk0 zk2)))) (zf14 (zf10 (zf10 zk0 zk1) (zf9 zk0 zk1)))))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 (zf10 zk2 (zf9 zk0 zk2)))) (zf14 (zf10 (zf10 zk0 zk1) (zf9 zk0 zk1))))))) ≡ (zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zk2)) (zf14 zk1)))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zk2)) (zf14 zk1)))))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf0-zf1-dist zf1-zf0-dist zf2 zf3 zf4 zf5 zf6 zf7 zf8 zf9 zf10 zf11 zf12 zf13 zf14 za0 za1 za2 za3 za4 za5 za6 za7 za8 za9 za10 za11 za12 za13 za14 za15 za16 za17 za18 za19 za20 za21 za22 za23 za24 za25 za26 za27 zk0 zk1 zk2 = (λ {R : Set}
      (f21 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 (zf2 x0 x1) x2 ≡ zf2 x0 (zf2 x1 x2) → R) → R)
      (f4 : (x0 : zs2) → (zf2 (zf4 (zf1 x0)) (zf14 x0) ≡ zf4 (zf1 zf0) → R) → R)
      (f22 : (x0 : zs0) → (x1 : zs0) → (zf2 x0 x1 ≡ zf2 x1 x0 → R) → R)
      (f23 : (x0 : zs0) → (zf2 (zf4 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f3 : (x0 : zs2) → (x1 : zs2) → (zf4 (zf9 x0 x1) ≡ zf2 (zf4 x0) (zf4 x1) → R) → R)
      (f11 : (x0 : zs2) → (x1 : zs2) → (x2 : zs2) → (zf9 x0 (zf10 x1 x2) ≡ zf10 (zf9 x0 x1) (zf9 x0 x2) → R) → R)
      (f14 : (x0 : zs2) → (zf9 x0 (zf1 zf0) ≡ x0 → R) → R)
      (f28 : (x0 : zs2) → (x1 : zs2) → (zf10 (zf1 x0) x1 ≡ zf1 (zf10 x0 x1) → R) → R)
      (f27 : (x0 : zs2) → (zf10 zf0 x0 ≡ x0 → R) → R)
      (f26 : (x0 : zs2) → (x1 : zs2) → (zf9 (zf1 x0) x1 ≡ zf10 x1 (zf9 x0 x1) → R) → R)
      (f13 : (x0 : zs2) → (x1 : zs2) → (x2 : zs2) → (zf10 (zf10 x0 x1) x2 ≡ zf10 x0 (zf10 x1 x2) → R) → R)
      (f6 : (x0 : zs0) → (zf11 (zf5 x0) ≡ zf11 x0 → R) → R)
      (f30 : zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 (zf10 zk2 (zf9 zk0 zk2)))) (zf14 (zf10 (zf10 zk0 zk1) (zf9 zk0 zk1)))))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 (zf10 zk2 (zf9 zk0 zk2)))) (zf14 (zf10 (zf10 zk0 zk1) (zf9 zk0 zk1)))))) ≡ zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zk2)) (zf14 zk1)))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zk2)) (zf14 zk1)))) → R) →
  let
    sF0 : zs2
    sF0 = zf1 zf0
    sF3 : zs0
    sF3 = zf2 (zf4 (zf1 sF0)) zf13
    sF15 : zs0
    sF15 = zf2 sF3 (zf4 (zf10 zk2 (zf9 zk0 zk2)))
    sF17 : zs2
    sF17 = zf9 zk0 zk1
    sF18 : zs2
    sF18 = zf10 (zf10 zk0 zk1) sF17
    sF19 : zs0
    sF19 = zf14 sF18
    sF20 : zs0
    sF20 = zf2 sF15 sF19
    sF22 : zs0
    sF22 = zf11 (zf5 sF20)
    sF24 : zs1
    sF24 = zf6 sF22 (zf12 (zf5 sF20))
    sF4 : zs0
    sF4 = zf4 zk2
    sF5 : zs0
    sF5 = zf2 sF3 sF4
    sF6 : zs0
    sF6 = zf14 zk1
    sF7 : zs0
    sF7 = zf2 sF5 sF6
  in
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 x0 (zf2 x1 x2) ≡ zf2 (zf2 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f21 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f56 →
  letp {(x0 : zs2) → (zf2 (zf14 x0) (zf4 (zf1 x0)) ≡ zf4 sF0 → R) → R} (λ x0 x2 → f4 x0 (λ x3 → f22 (zf4 (zf1 x0)) (zf14 x0) (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x4) x3)))) λ f123 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf2 (zf4 x0) (zf4 x1) ≡ zf4 (zf9 x0 x1) → R) → R} (λ x0 x1 x2 → f3 x0 x1 (λ x3 → x2 (sym x3))) λ f38 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf1 (zf10 x0 x1) ≡ zf10 (zf1 x0) x1 → R) → R} (λ x0 x1 x2 → f28 x0 x1 (λ x3 → x2 (sym x3))) λ f63 →
  letp {(x0 : zs2) → (x1 : zs2) → (zf10 x1 (zf9 x0 x1) ≡ zf9 (zf1 x0) x1 → R) → R} (λ x0 x1 x2 → f26 x0 x1 (λ x3 → x2 (sym x3))) λ f61 →
  letp {(sF7 ≡ sF20 → R) → R} (λ x1 → f56 sF19 (zf4 (zf1 sF18)) sF7 (λ x2 → f123 sF18 (λ x3 → f23 sF7 (λ x4 → f22 (zf4 (zf1 sF18)) sF7 (λ x5 → f56 sF5 sF6 (zf4 (zf1 sF18)) (λ x6 → f56 sF6 (zf4 (zf1 zk1)) (zf4 (zf1 zk0)) (λ x7 → f123 zk1 (λ x8 → f23 (zf4 (zf1 zk0)) (λ x9 → f22 (zf4 (zf1 zk0)) (zf4 (zf1 zk1)) (λ x10 → f38 (zf1 zk0) (zf1 zk1) (λ x11 → f11 (zf1 zk0) sF0 zk1 (λ x12 → f14 (zf1 zk0) (λ x13 → f63 zf0 zk1 (λ x14 → f27 zk1 (λ x15 → f61 zk0 zk1 (λ x16 → f63 zk0 (zf10 zk1 sF17) (λ x17 → f13 zk0 zk1 sF17 (λ x18 → f56 sF3 sF4 (zf4 (zf1 zk0)) (λ x19 → f38 (zf1 zk0) zk2 (λ x20 → f22 (zf4 (zf1 zk0)) sF4 (λ x21 → f61 zk0 zk2 (λ x22 → f22 sF19 sF15 (λ x23 → x1 (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x45 → zf2 x45 sF7) (sym {A = zs0} x3)) (trans {A = zs0} (sym {A = zs0} x2) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x43 → zf2 sF19 x43) x5) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x26 → zf2 sF19 x26) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x31 → zf2 sF5 x31) (trans {A = zs0} (cong {A = zs2} {B = zs0} (λ x32 → zf2 sF6 (zf4 x32)) (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x33 → zf1 x33) x18) (trans {A = zs2} x17 (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x35 → zf10 (zf1 zk0) x35) x16) (trans {A = zs2} (cong {A = zs2} {B = zs2} (λ x38 → zf10 x38 (zf9 (zf1 zk0) zk1)) (sym {A = zs2} x13)) (trans {A = zs2} (sym {A = zs2} x12) (cong {A = zs2} {B = zs2} (λ x36 → zf9 (zf1 zk0) x36) (trans {A = zs2} (sym {A = zs2} x14) (cong {A = zs2} {B = zs2} (λ x37 → zf1 x37) x15))))))))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x39 → zf2 sF6 x39) (trans {A = zs0} (sym {A = zs0} x11) x10)) (trans {A = zs0} x7 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x42 → zf2 x42 (zf4 (zf1 zk0))) x8) x9))))) (trans {A = zs0} (sym {A = zs0} x19) (cong {A = zs0} {B = zs0} (λ x28 → zf2 sF3 x28) (trans {A = zs0} (sym {A = zs0} x21) (trans {A = zs0} x20 (cong {A = zs2} {B = zs0} (λ x29 → zf4 x29) (sym {A = zs2} x22))))))))) (trans {A = zs0} x23 refl))))))))))))))))))))))))))))) λ f25079 →
  letp {(x0 : zs0) → (zf11 x0 ≡ zf11 (zf5 x0) → R) → R} (λ x0 x1 → f6 x0 (λ x2 → x1 (sym x2))) λ f41 →
  letp {R} (f25079 (λ x0 → f41 sF20 (λ x1 → f25079 (λ x2 → f41 sF7 (λ x3 → f30 (trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x7 → zf6 sF22 x7) (trans {A = zs0} refl (cong {A = zs0} {B = zs0} (λ x8 → zf12 x8) (trans {A = zs0} refl (cong {A = zs0} {B = zs0} (λ x9 → zf5 x9) (sym {A = zs0} x0)))))) (cong {A = zs0} {B = zs1} (λ x4 → zf6 x4 (zf12 (zf5 sF7))) (trans {A = zs0} (sym {A = zs0} x1) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x6 → zf11 x6) (sym {A = zs0} x2)) x3)))))))))) λ f25204 →
  f25204)
    (λ x0 x1 x2 h0 → h0 (za20 x0 x1 x2))  -- f21
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 x1 h0 → h0 (za21 x0 x1))  -- f22
    (λ x0 h0 → h0 (za22 x0))  -- f23
    (λ x0 x1 h0 → h0 (za2 x0 x1))  -- f3
    (λ x0 x1 x2 h0 → h0 (za10 x0 x1 x2))  -- f11
    (λ x0 h0 → h0 (za13 x0))  -- f14
    (λ x0 x1 h0 → h0 (za27 x0 x1))  -- f28
    (λ x0 h0 → h0 (za26 x0))  -- f27
    (λ x0 x1 h0 → h0 (za25 x0 x1))  -- f26
    (λ x0 x1 x2 h0 → h0 (za12 x0 x1 x2))  -- f13
    (λ x0 h0 → h0 (za5 x0))  -- f6
    (λ g → g)  -- f30

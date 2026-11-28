module VampireProofs.ComplexKept.Construction.*ᶜ-idl where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf0-zf1-dist : ∀ zc0 → zf0 ≡ zf1 zc0 → ⊥) → (zf1-zf0-dist : ∀ zb0 → zf1 zb0 ≡ zf0 → ⊥) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (za0 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf3 zb1 zb2) zb0) ≡ (zf3 (zf2 zb1 zb0) (zf2 zb2 zb0))) → (za1 : ∀ (zb0 : zs1) → zb0 ≡ (zf6 (zf7 zb0) (zf8 zb0))) → (za2 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za3 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za4 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za5 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za6 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za7 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za8 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za9 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (zk0 : zs1) → (zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0)))) ≡ zk0
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf0-zf1-dist zf1-zf0-dist zf2 zf3 zf4 zf5 zf6 zf7 zf8 za0 za1 za2 za3 za4 za5 za6 za7 za8 za9 zk0 = (λ {R : Set}
      (f12 : zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0))) ≡ zk0 → R)
      (f4 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R)
      (f9 : (x0 : zs0) → (zf2 (zf4 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f3 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 (zf3 x0 x1) x2 ≡ zf3 x0 (zf3 x1 x2) → R) → R)
      (f6 : (x0 : zs0) → (zf3 (zf5 x0) x0 ≡ zf4 zf0 → R) → R)
      (f1 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 (zf3 x1 x2) x0 ≡ zf3 (zf2 x1 x0) (zf2 x2 x0) → R) → R)
      (f5 : (x0 : zs0) → (zf3 (zf4 zf0) x0 ≡ x0 → R) → R)
      (f2 : (x0 : zs1) → (x0 ≡ zf6 (zf7 x0) (zf8 x0) → R) → R) →
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 x0 (zf3 x1 x2) ≡ zf3 (zf3 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f3 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f19 →
  letp {(x0 : zs0) → (zf4 zf0 ≡ zf3 (zf5 x0) x0 → R) → R} (λ x0 x1 → f6 x0 (λ x2 → x1 (sym x2))) λ f22 →
  letp {(x0 : zs0) → (zf3 x0 (zf4 zf0) ≡ x0 → R) → R} (λ x0 x2 → f5 x0 (λ x3 → f4 (zf4 zf0) x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x4) x3)))) λ f33 →
  letp {(x0 : zs0) → (zf4 zf0 ≡ zf2 (zf4 zf0) x0 → R) → R} (λ x0 x2 → f19 x0 (zf2 (zf4 zf0) x0) (zf5 (zf3 x0 (zf2 (zf4 zf0) x0))) (λ x3 → f4 (zf5 (zf3 x0 (zf2 (zf4 zf0) x0))) (zf3 x0 (zf2 (zf4 zf0) x0)) (λ x4 → f22 (zf3 x0 (zf2 (zf4 zf0) x0)) (λ x5 → f1 x0 (zf4 (zf1 zf0)) (zf4 zf0) (λ x6 → f9 x0 (λ x7 → f33 (zf4 (zf1 zf0)) (λ x8 → f9 x0 (λ x9 → f19 (zf5 x0) x0 (zf2 (zf4 zf0) x0) (λ x10 → f22 x0 (λ x11 → f4 (zf3 x0 (zf2 (zf4 zf0) x0)) (zf5 x0) (λ x12 → f19 x0 (zf2 (zf4 zf0) x0) (zf5 x0) (λ x13 → f5 (zf2 (zf4 zf0) x0) (λ x14 → x2 (trans {A = zs0} x5 (trans {A = zs0} x4 (trans {A = zs0} (sym {A = zs0} x3) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x20 → zf3 x0 (zf3 (zf2 (zf4 zf0) x0) (zf5 x20))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x23 → zf3 x23 (zf2 (zf4 zf0) x0)) (sym {A = zs0} x7)) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x22 → zf2 x22 x0) x8) x9)))) (trans {A = zs0} x13 (trans {A = zs0} x12 (trans {A = zs0} x10 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x19 → zf3 x19 (zf2 (zf4 zf0) x0)) (sym {A = zs0} x11)) x14))))))))))))))))))))) λ f786 →
  letp {R} (f4 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0)) (λ x0 → f9 (zf8 zk0) (λ x1 → f4 (zf2 (zf4 zf0) (zf7 zk0)) (zf8 zk0) (λ x2 → f9 (zf7 zk0) (λ x3 → f786 (zf7 zk0) (λ x4 → f4 (zf8 zk0) (zf4 zf0) (λ x5 → f5 (zf8 zk0) (λ x6 → f786 (zf8 zk0) (λ x7 → f22 (zf4 zf0) (λ x8 → f33 (zf5 (zf4 zf0)) (λ x9 → f4 (zf7 zk0) (zf4 zf0) (λ x10 → f5 (zf7 zk0) (λ x11 → f2 zk0 (λ x12 → let x25 : zk0 ≡ zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0))) ; x25 = trans {A = zs1} x12 (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x13 → zf6 x13 (zf8 zk0)) (sym {A = zs0} x11)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x14 → zf6 x14 (zf8 zk0)) (sym {A = zs0} x10)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x15 → zf6 (zf3 (zf7 zk0) x15) (zf8 zk0)) (trans {A = zs0} x8 x9)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x17 → zf6 (zf3 (zf7 zk0) (zf5 x17)) (zf8 zk0)) x7) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x18 → zf6 (zf3 (zf7 zk0) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) x18) (sym {A = zs0} x6)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x19 → zf6 (zf3 (zf7 zk0) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) x19) (sym {A = zs0} x5)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x20 → zf6 (zf3 (zf7 zk0) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf8 zk0) x20)) x4) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x21 → zf6 (zf3 x21 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf8 zk0) (zf2 (zf4 zf0) (zf7 zk0)))) (sym {A = zs0} x3)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x22 → zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) x22) (sym {A = zs0} x2)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x23 → zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 zf0) (zf7 zk0)) x23)) (sym {A = zs0} x1)) (cong {A = zs0} {B = zs1} (λ x24 → zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) x24) (sym {A = zs0} x0)))))))))))) in f12 (sym x25))))))))))))))) λ f993 →
  f993)
    (λ g → g)  -- f12
    (λ x0 x1 h0 → h0 (za3 x0 x1))  -- f4
    (λ x0 h0 → h0 (za8 x0))  -- f9
    (λ x0 x1 x2 h0 → h0 (za2 x0 x1 x2))  -- f3
    (λ x0 h0 → h0 (za5 x0))  -- f6
    (λ x0 x1 x2 h0 → h0 (za0 x0 x1 x2))  -- f1
    (λ x0 h0 → h0 (za4 x0))  -- f5
    (λ x0 h0 → h0 (za1 x0))  -- f2

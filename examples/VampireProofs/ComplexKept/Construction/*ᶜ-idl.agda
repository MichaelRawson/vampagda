module VampireProofs.ComplexKept.Construction.*ᶜ-idl where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (za0 : ∀ (zb0 : zs1) → zb0 ≡ (zf6 (zf7 zb0) (zf8 zb0))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za2 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za3 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za4 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za6 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za7 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (zk0 : zs1) → (zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0)))) ≡ zk0
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 za0 za1 za2 za3 za4 za5 za6 za7 za8 zk0 = (λ {R : Set}
      (f11 : zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0))) ≡ zk0 → R)
      (f8 : (x0 : zs0) → (zf2 (zf4 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f2 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 (zf3 x0 x1) x2 ≡ zf3 x0 (zf3 x1 x2) → R) → R)
      (f5 : (x0 : zs0) → (zf3 (zf5 x0) x0 ≡ zf4 zf0 → R) → R)
      (f3 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R)
      (f4 : (x0 : zs0) → (zf3 (zf4 zf0) x0 ≡ x0 → R) → R)
      (f9 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 x0 (zf3 x1 x2) ≡ zf3 (zf2 x0 x1) (zf2 x0 x2) → R) → R)
      (f7 : (x0 : zs0) → (x1 : zs0) → (zf2 x0 x1 ≡ zf2 x1 x0 → R) → R)
      (f1 : (x0 : zs1) → (x0 ≡ zf6 (zf7 x0) (zf8 x0) → R) → R) →
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 x0 (zf3 x1 x2) ≡ zf3 (zf3 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f2 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f17 →
  letp {(x0 : zs0) → (zf4 zf0 ≡ zf3 x0 (zf5 x0) → R) → R} (λ x0 x2 → f5 x0 (λ x3 → f3 (zf5 x0) x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x3) x4)))) λ f27 →
  letp {(x0 : zs0) → (x1 : zs0) → (zf3 x0 (zf3 (zf5 x0) x1) ≡ x1 → R) → R} (λ x0 x1 x3 → f17 x0 (zf5 x0) x1 (λ x4 → f27 x0 (λ x5 → f4 x1 (λ x6 → x3 (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf3 x8 x1) (sym {A = zs0} x5)) x6)))))) λ f70 →
  letp {(x0 : zs0) → (zf3 x0 (zf4 zf0) ≡ x0 → R) → R} (λ x0 x2 → f4 x0 (λ x3 → f3 (zf4 zf0) x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x4) x3)))) λ f32 →
  letp {(x0 : zs0) → (zf5 (zf5 x0) ≡ x0 → R) → R} (λ x0 x2 → f70 x0 (zf5 (zf5 x0)) (λ x3 → f27 (zf5 x0) (λ x4 → f32 x0 (λ x5 → x2 (trans {A = zs0} (sym {A = zs0} x3) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x7 → zf3 x0 x7) (sym {A = zs0} x4)) x5)))))) λ f137 →
  letp {(x0 : zs0) → (zf2 x0 (zf4 (zf1 zf0)) ≡ x0 → R) → R} (λ x0 x2 → f7 x0 (zf4 (zf1 zf0)) (λ x3 → f8 x0 (λ x4 → x2 (trans {A = zs0} x3 x4)))) λ f40 →
  letp {(x0 : zs0) → (zf3 x0 (zf2 x0 (zf4 zf0)) ≡ x0 → R) → R} (λ x0 x2 → f9 x0 (zf4 (zf1 zf0)) (zf4 zf0) (λ x3 → f40 x0 (λ x4 → f32 (zf4 (zf1 zf0)) (λ x5 → f40 x0 (λ x6 → x2 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x9 → zf3 x9 (zf2 x0 (zf4 zf0))) (sym {A = zs0} x4)) (trans {A = zs0} (sym {A = zs0} x3) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf2 x0 x8) x5) x6)))))))) λ f3631 →
  letp {R} (f8 (zf8 zk0) (λ x0 → f8 (zf7 zk0) (λ x1 → f70 (zf5 (zf2 (zf4 zf0) (zf8 zk0))) (zf3 (zf8 zk0) (zf5 (zf3 (zf5 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf8 zk0)))) (λ x2 → f27 (zf3 (zf5 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf8 zk0)) (λ x3 → f17 (zf5 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf8 zk0) (zf5 (zf3 (zf5 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf8 zk0))) (λ x4 → f32 (zf5 (zf2 (zf4 zf0) (zf8 zk0))) (λ x5 → f137 (zf2 (zf4 zf0) (zf8 zk0)) (λ x6 → f3 (zf2 (zf4 zf0) (zf8 zk0)) (zf8 zk0) (λ x7 → f3631 (zf8 zk0) (λ x8 → f7 (zf8 zk0) (zf4 zf0) (λ x9 → f27 (zf8 zk0) (λ x10 → f3 (zf7 zk0) (zf4 zf0) (λ x11 → f4 (zf7 zk0) (λ x12 → f70 (zf5 (zf7 zk0)) (zf2 (zf5 (zf5 (zf7 zk0))) (zf4 zf0)) (λ x13 → f3631 (zf5 (zf5 (zf7 zk0))) (λ x14 → f7 (zf5 (zf5 (zf7 zk0))) (zf4 zf0) (λ x15 → f27 (zf5 (zf7 zk0)) (λ x16 → f137 (zf7 zk0) (λ x17 → f3 (zf8 zk0) (zf4 zf0) (λ x18 → f4 (zf8 zk0) (λ x19 → f1 zk0 (λ x20 → let x41 : zk0 ≡ zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf2 (zf4 (zf1 zf0)) (zf8 zk0)) (zf2 (zf4 zf0) (zf7 zk0))) ; x41 = trans {A = zs1} x20 (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x21 → zf6 (zf7 zk0) x21) (sym {A = zs0} x19)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x22 → zf6 (zf7 zk0) x22) (sym {A = zs0} x18)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x23 → zf6 (zf7 zk0) (zf3 (zf8 zk0) x23)) (trans {A = zs0} x16 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x27 → zf3 (zf5 (zf7 zk0)) x27) (sym {A = zs0} x14)) (trans {A = zs0} x13 (trans {A = zs0} x15 (cong {A = zs0} {B = zs0} (λ x24 → zf2 (zf4 zf0) x24) x17)))))) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x28 → zf6 x28 (zf3 (zf8 zk0) (zf2 (zf4 zf0) (zf7 zk0)))) (sym {A = zs0} x12)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x29 → zf6 x29 (zf3 (zf8 zk0) (zf2 (zf4 zf0) (zf7 zk0)))) (sym {A = zs0} x11)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x30 → zf6 (zf3 (zf7 zk0) x30) (zf3 (zf8 zk0) (zf2 (zf4 zf0) (zf7 zk0)))) (trans {A = zs0} x10 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x32 → zf3 (zf8 zk0) (zf5 x32)) (trans {A = zs0} (sym {A = zs0} x8) (cong {A = zs0} {B = zs0} (λ x33 → zf3 (zf8 zk0) x33) x9))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x34 → zf3 (zf8 zk0) (zf5 x34)) (sym {A = zs0} x7)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x35 → zf3 (zf8 zk0) (zf5 (zf3 x35 (zf8 zk0)))) (sym {A = zs0} x6)) (trans {A = zs0} (sym {A = zs0} x2) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x37 → zf3 (zf5 (zf2 (zf4 zf0) (zf8 zk0))) x37) (trans {A = zs0} x4 (sym {A = zs0} x3))) x5))))))) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x39 → zf6 (zf3 x39 (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 (zf8 zk0) (zf2 (zf4 zf0) (zf7 zk0)))) (sym {A = zs0} x1)) (cong {A = zs0} {B = zs1} (λ x40 → zf6 (zf3 (zf2 (zf4 (zf1 zf0)) (zf7 zk0)) (zf5 (zf2 (zf4 zf0) (zf8 zk0)))) (zf3 x40 (zf2 (zf4 zf0) (zf7 zk0)))) (sym {A = zs0} x0))))))))) in f11 (sym x41))))))))))))))))))))))) λ f4299 →
  f4299)
    (λ g → g)  -- f11
    (λ x0 h0 → h0 (za7 x0))  -- f8
    (λ x0 x1 x2 h0 → h0 (za1 x0 x1 x2))  -- f2
    (λ x0 h0 → h0 (za4 x0))  -- f5
    (λ x0 x1 h0 → h0 (za2 x0 x1))  -- f3
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 x1 x2 h0 → h0 (za8 x0 x1 x2))  -- f9
    (λ x0 x1 h0 → h0 (za6 x0 x1))  -- f7
    (λ x0 h0 → h0 (za0 x0))  -- f1

module VampireProofs.Printed.ze-uniq where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zf0 : zs0 → zs0 → zs0) → (zf1 : zs0 → zs0) → (zf2 : zs0) → (za0 : ∀ (zb0 : zs0) → (zf0 zf2 zb0) ≡ zb0) → (za1 : ∀ (zb0 : zs0) → (zf0 (zf1 zb0) zb0) ≡ zf2) → (za2 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf0 (zf0 zb0 zb1) zb2) ≡ (zf0 zb0 (zf0 zb1 zb2))) → (zk0 : zs0) → (zk1 : zs0) → (zh0 : (zf0 zk0 zk1) ≡ zk1) → zk0 ≡ zf2
proof zs0 zf0 zf1 zf2 za0 za1 za2 zk0 zk1 zh0 = (λ {R : Set}
      (f3 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 (zf0 x0 x1) x2 ≡ zf0 x0 (zf0 x1 x2) → R) → R)
      (f4 : (zf0 zk0 zk1 ≡ zk1 → R) → R)
      (f2 : (x0 : zs0) → (zf0 (zf1 x0) x0 ≡ zf2 → R) → R)
      (f1 : (x0 : zs0) → (zf0 zf2 x0 ≡ x0 → R) → R)
      (f6 : zk0 ≡ zf2 → R) →
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 x0 (zf0 x1 x2) ≡ zf0 (zf0 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f3 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f10 →
  letp {(x0 : zs0) → (zf2 ≡ zf0 (zf1 x0) x0 → R) → R} (λ x0 x1 → f2 x0 (λ x2 → x1 (sym x2))) λ f9 →
  letp {(x0 : zs0) → (x1 : zs0) → (zf0 (zf1 x0) (zf0 x0 x1) ≡ x1 → R) → R} (λ x0 x1 x3 → f10 (zf1 x0) x0 x1 (λ x4 → f9 x0 (λ x5 → f1 x1 (λ x6 → x3 (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf0 x8 x1) (sym {A = zs0} x5)) x6)))))) λ f17 →
  letp {(x0 : zs0) → (x1 : zs0) → (zf0 x1 x0 ≡ zf0 (zf1 (zf1 x1)) x0 → R) → R} (λ x0 x1 x3 → f17 (zf1 x1) (zf0 x1 x0) (λ x4 → f17 x1 x0 (λ x5 → x3 (trans {A = zs0} (sym {A = zs0} x4) (cong {A = zs0} {B = zs0} (λ x6 → zf0 (zf1 (zf1 x1)) x6) x5))))) λ f22 →
  letp {R} (f10 zk0 zk1 (zf1 zk1) (λ x0 → f4 (λ x1 → f9 (zf1 zk1) (λ x2 → f22 (zf1 zk1) zk1 (λ x3 → f17 (zf1 zk0) zk0 (λ x4 → f9 zk0 (λ x5 → f22 zf2 zk0 (λ x6 → f6 (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x9 → zf0 (zf1 (zf1 zk0)) x9) (sym {A = zs0} x5)) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x10 → zf0 zk0 x10) (trans {A = zs0} x2 (sym {A = zs0} x3))) (trans {A = zs0} x0 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x12 → zf0 x12 (zf1 zk1)) x1) (trans {A = zs0} x3 (sym {A = zs0} x2)))))))))))))))) λ f93 →
  f93)
    (λ x0 x1 x2 h0 → h0 (za2 x0 x1 x2))  -- f3
    (λ h0 → h0 (zh0))  -- f4
    (λ x0 h0 → h0 (za1 x0))  -- f2
    (λ x0 h0 → h0 (za0 x0))  -- f1
    (λ g → g)  -- f6

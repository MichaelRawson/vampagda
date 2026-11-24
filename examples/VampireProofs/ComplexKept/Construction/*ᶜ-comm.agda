module VampireProofs.ComplexKept.Construction.*ᶜ-comm where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (za0 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za1 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za2 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za3 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za4 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za5 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za6 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za7 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (zk0 : zs1) → (zk1 : zs1) → (zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk0) (zf8 zk1)))) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) (zf2 (zf8 zk0) (zf7 zk1)))) ≡ (zf6 (zf3 (zf2 (zf7 zk1) (zf7 zk0)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf8 zk1) (zf7 zk0))))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf2 zf3 zf4 zf5 zf6 zf7 zf8 za0 za1 za2 za3 za4 za5 za6 za7 zk0 zk1 = (λ {R : Set}
      (f10 : zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk0) (zf8 zk1)))) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) (zf2 (zf8 zk0) (zf7 zk1))) ≡ zf6 (zf3 (zf2 (zf7 zk1) (zf7 zk0)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf8 zk1) (zf7 zk0))) → R)
      (f6 : (x0 : zs0) → (x1 : zs0) → (zf2 x0 x1 ≡ zf2 x1 x0 → R) → R)
      (f2 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R) →
  letp {R} (f6 (zf7 zk1) (zf7 zk0) (λ x0 → f6 (zf8 zk1) (zf7 zk0) (λ x1 → f2 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf7 zk0) (zf8 zk1)) (λ x2 → f6 (zf8 zk1) (zf8 zk0) (λ x3 → f6 (zf8 zk0) (zf7 zk1) (λ x4 → let x9 : zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk0) (zf8 zk1)))) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) (zf2 (zf8 zk0) (zf7 zk1))) ≡ zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf8 zk1) (zf7 zk0))) ; x9 = trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x5 → zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk0) (zf8 zk1)))) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) x5)) x4) (trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x6 → zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 x6)) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) (zf2 (zf7 zk1) (zf8 zk0)))) (sym {A = zs0} x3)) (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x7 → zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) x7) (sym {A = zs0} x2)) (cong {A = zs0} {B = zs1} (λ x8 → zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) x8)) (sym {A = zs0} x1))))) in let x11 : zf6 (zf3 (zf2 (zf7 zk1) (zf7 zk0)) (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf8 zk1) (zf7 zk0))) ≡ zf6 (zf3 (zf2 (zf7 zk0) (zf7 zk1)) (zf5 (zf2 (zf8 zk0) (zf8 zk1)))) (zf3 (zf2 (zf7 zk0) (zf8 zk1)) (zf2 (zf8 zk0) (zf7 zk1))) ; x11 = trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x10 → zf6 (zf3 x10 (zf5 (zf2 (zf8 zk1) (zf8 zk0)))) (zf3 (zf2 (zf7 zk1) (zf8 zk0)) (zf2 (zf8 zk1) (zf7 zk0)))) x0) (sym {A = zs1} x9) in f10 (sym x11))))))) λ f30 →
  f30)
    (λ g → g)  -- f10
    (λ x0 x1 h0 → h0 (za5 x0 x1))  -- f6
    (λ x0 x1 h0 → h0 (za1 x0 x1))  -- f2

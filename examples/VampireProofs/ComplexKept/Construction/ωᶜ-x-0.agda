module VampireProofs.ComplexKept.Construction.ωᶜ-x-0 where

-- written by print-vampire-proof: Vampire's proof, translated by isinglass

open import Agda.Builtin.Equality
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using ([_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)

letp : {A B : Set} → A → (A → B) → B
letp a k = k a

proof : (zs0 : Set) → (zs1 : Set) → (zs2 : Set) → (zf0 : zs2) → (zf1 : zs2 → zs2) → (zf1-inj0 : ∀ zb0 zc0 → zf1 zb0 ≡ zf1 zc0 → zb0 ≡ zc0) → (zf1-cong : ∀ zb0 zc0 → zb0 ≡ zc0 → zf1 zb0 ≡ zf1 zc0) → (zf0-zf1-dist : ∀ zc0 → zf0 ≡ zf1 zc0 → ⊥) → (zf1-zf0-dist : ∀ zb0 → zf1 zb0 ≡ zf0 → ⊥) → (zf2 : zs0 → zs0 → zs0) → (zf3 : zs0 → zs0 → zs0) → (zf4 : zs2 → zs0) → (zf5 : zs0 → zs0) → (zf6 : zs0 → zs0 → zs1) → (zf7 : zs1 → zs0) → (zf8 : zs1 → zs0) → (zf9 : zs2 → zs2 → zs2) → (zf10 : zs2 → zs2 → zs2) → (zf11 : zs0 → zs0) → (zf12 : zs0 → zs0) → (zf13 : zs0) → (zf14 : zs2 → zs0) → (za0 : ∀ (zb0 : zs2) (zb1 : zs2) → ((zf4 zb0) ≡ (zf4 zb1) → zb0 ≡ zb1)) → (za1 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf4 (zf10 zb0 zb1)) ≡ (zf3 (zf4 zb0) (zf4 zb1))) → (za2 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf4 (zf9 zb0 zb1)) ≡ (zf2 (zf4 zb0) (zf4 zb1))) → (za3 : ∀ (zb0 : zs2) → (zf2 (zf4 (zf1 zb0)) (zf14 zb0)) ≡ (zf4 (zf1 zf0))) → (za4 : ∀ (zb0 : zs0) → (zf12 (zf5 zb0)) ≡ (zf5 (zf12 zb0))) → (za5 : ∀ (zb0 : zs0) → (zf11 (zf5 zb0)) ≡ (zf11 zb0)) → (za6 : ∀ (zb0 : zs2) → (zf12 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zb0))) ≡ (zf4 zf0)) → (za7 : ∀ (zb0 : zs2) → (zf11 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zb0))) ≡ (zf4 (zf1 zf0))) → (za8 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf12 (zf3 zb0 zb1)) ≡ (zf3 (zf2 (zf12 zb0) (zf11 zb1)) (zf2 (zf11 zb0) (zf12 zb1)))) → (za9 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf11 (zf3 zb0 zb1)) ≡ (zf3 (zf2 (zf11 zb0) (zf11 zb1)) (zf5 (zf2 (zf12 zb0) (zf12 zb1))))) → (za10 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf9 zb0 (zf10 zb1 zb2)) ≡ (zf10 (zf9 zb0 zb1) (zf9 zb0 zb2))) → (za11 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf10 zb0 zb1) ≡ (zf10 zb1 zb0)) → (za12 : ∀ (zb0 : zs2) (zb1 : zs2) (zb2 : zs2) → (zf10 (zf10 zb0 zb1) zb2) ≡ (zf10 zb0 (zf10 zb1 zb2))) → (za13 : ∀ (zb0 : zs2) → (zf9 zb0 (zf1 zf0)) ≡ zb0) → (za14 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf3 zb1 zb2) zb0) ≡ (zf3 (zf2 zb1 zb0) (zf2 zb2 zb0))) → (za15 : ∀ (zb0 : zs1) → zb0 ≡ (zf6 (zf7 zb0) (zf8 zb0))) → (za16 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf3 (zf3 zb0 zb1) zb2) ≡ (zf3 zb0 (zf3 zb1 zb2))) → (za17 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf3 zb0 zb1) ≡ (zf3 zb1 zb0)) → (za18 : ∀ (zb0 : zs0) → (zf3 (zf4 zf0) zb0) ≡ zb0) → (za19 : ∀ (zb0 : zs0) → (zf3 (zf5 zb0) zb0) ≡ (zf4 zf0)) → (za20 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 (zf2 zb0 zb1) zb2) ≡ (zf2 zb0 (zf2 zb1 zb2))) → (za21 : ∀ (zb0 : zs0) (zb1 : zs0) → (zf2 zb0 zb1) ≡ (zf2 zb1 zb0)) → (za22 : ∀ (zb0 : zs0) → (zf2 (zf4 (zf1 zf0)) zb0) ≡ zb0) → (za23 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf2 zb0 (zf3 zb1 zb2)) ≡ (zf3 (zf2 zb0 zb1) (zf2 zb0 zb2))) → (za24 : ∀ (zb0 : zs2) → (zf9 zf0 zb0) ≡ zf0) → (za25 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf9 (zf1 zb0) zb1) ≡ (zf10 zb1 (zf9 zb0 zb1))) → (za26 : ∀ (zb0 : zs2) → (zf10 zf0 zb0) ≡ zb0) → (za27 : ∀ (zb0 : zs2) (zb1 : zs2) → (zf10 (zf1 zb0) zb1) ≡ (zf1 (zf10 zb0 zb1))) → (zk0 : zs2) → (zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zf0)) (zf14 zk0)))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zf0)) (zf14 zk0))))) ≡ (zf6 (zf4 (zf1 zf0)) (zf4 zf0))
proof zs0 zs1 zs2 zf0 zf1 zf1-inj0 zf1-cong zf0-zf1-dist zf1-zf0-dist zf2 zf3 zf4 zf5 zf6 zf7 zf8 zf9 zf10 zf11 zf12 zf13 zf14 za0 za1 za2 za3 za4 za5 za6 za7 za8 za9 za10 za11 za12 za13 za14 za15 za16 za17 za18 za19 za20 za21 za22 za23 za24 za25 za26 za27 zk0 = (λ {R : Set}
      (f6 : (x0 : zs0) → (zf11 (zf5 x0) ≡ zf11 x0 → R) → R)
      (f21 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 (zf2 x0 x1) x2 ≡ zf2 x0 (zf2 x1 x2) → R) → R)
      (f3 : (x0 : zs2) → (x1 : zs2) → (zf4 (zf9 x0 x1) ≡ zf2 (zf4 x0) (zf4 x1) → R) → R)
      (f25 : (x0 : zs2) → (zf9 zf0 x0 ≡ zf0 → R) → R)
      (f22 : (x0 : zs0) → (x1 : zs0) → (zf2 x0 x1 ≡ zf2 x1 x0 → R) → R)
      (f4 : (x0 : zs2) → (zf2 (zf4 (zf1 x0)) (zf14 x0) ≡ zf4 (zf1 zf0) → R) → R)
      (f23 : (x0 : zs0) → (zf2 (zf4 (zf1 zf0)) x0 ≡ x0 → R) → R)
      (f8 : (x0 : zs2) → (zf11 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 x0)) ≡ zf4 (zf1 zf0) → R) → R)
      (f17 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 (zf3 x0 x1) x2 ≡ zf3 x0 (zf3 x1 x2) → R) → R)
      (f20 : (x0 : zs0) → (zf3 (zf5 x0) x0 ≡ zf4 zf0 → R) → R)
      (f5 : (x0 : zs0) → (zf12 (zf5 x0) ≡ zf5 (zf12 x0) → R) → R)
      (f18 : (x0 : zs0) → (x1 : zs0) → (zf3 x0 x1 ≡ zf3 x1 x0 → R) → R)
      (f19 : (x0 : zs0) → (zf3 (zf4 zf0) x0 ≡ x0 → R) → R)
      (f7 : (x0 : zs2) → (zf12 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 x0)) ≡ zf4 zf0 → R) → R)
      (f30 : zf6 (zf11 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zf0)) (zf14 zk0)))) (zf12 (zf5 (zf2 (zf2 (zf2 (zf4 (zf1 (zf1 zf0))) zf13) (zf4 zf0)) (zf14 zk0)))) ≡ zf6 (zf4 (zf1 zf0)) (zf4 zf0) → R) →
  let
    sF0 : zs2
    sF0 = zf1 zf0
    sF4 : zs2
    sF4 = zf1 sF0
    sF5 : zs0
    sF5 = zf4 sF4
    sF6 : zs0
    sF6 = zf2 sF5 zf13
    sF2 : zs0
    sF2 = zf4 zf0
    sF7 : zs0
    sF7 = zf2 sF6 sF2
    sF8 : zs0
    sF8 = zf14 zk0
    sF9 : zs0
    sF9 = zf2 sF7 sF8
    sF10 : zs0
    sF10 = zf5 sF9
    sF12 : zs0
    sF12 = zf12 sF10
    sF13 : zs1
    sF13 = zf6 (zf11 sF10) sF12
    sF1 : zs0
    sF1 = zf4 sF0
  in
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf2 x0 (zf2 x1 x2) ≡ zf2 (zf2 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f21 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f56 →
  letp {(x0 : zs2) → (sF2 ≡ zf2 sF2 (zf4 x0) → R) → R} (λ x0 x2 → f3 zf0 x0 (λ x3 → f25 x0 (λ x4 → x2 (trans {A = zs0} (cong {A = zs2} {B = zs0} (λ x5 → zf4 x5) (sym {A = zs2} x4)) x3)))) λ f810 →
  letp {(x0 : zs0) → (zf2 sF2 x0 ≡ zf2 sF2 (zf2 sF2 x0) → R) → R} (λ x0 x2 → f56 sF2 sF2 x0 (λ x3 → f810 zf0 (λ x4 → x2 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x5 → zf2 x5 x0) x4) (sym {A = zs0} x3))))) λ f3453 →
  letp {(sF7 ≡ zf2 sF2 sF6 → R) → R} (λ x1 → f22 sF6 sF2 (λ x2 → x1 (trans {A = zs0} refl x2))) λ f99 →
  letp {(x0 : zs0) → (zf2 sF2 (zf2 sF6 x0) ≡ zf2 sF7 x0 → R) → R} (λ x0 x2 → f56 sF2 sF6 x0 (λ x3 → f99 (λ x4 → x2 (trans {A = zs0} x3 (cong {A = zs0} {B = zs0} (λ x5 → zf2 x5 x0) (sym {A = zs0} x4)))))) λ f3455 →
  letp {(x0 : zs2) → (sF1 ≡ zf2 (zf14 x0) (zf4 (zf1 x0)) → R) → R} (λ x0 x2 → f4 x0 (λ x3 → f22 (zf4 (zf1 x0)) (zf14 x0) (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x3) x4)))) λ f105 →
  letp {(sF7 ≡ sF9 → R) → R} (λ x1 → f3453 (zf2 sF6 sF8) (λ x2 → f3455 sF8 (λ x3 → f56 sF7 sF8 sF2 (λ x4 → f22 sF8 sF2 (λ x5 → f56 sF8 (zf4 (zf1 zk0)) sF2 (λ x6 → f105 zk0 (λ x7 → f23 sF2 (λ x8 → f22 (zf4 (zf1 zk0)) sF2 (λ x9 → f810 (zf1 zk0) (λ x10 → f22 sF8 sF2 (λ x11 → f22 sF9 sF2 (λ x12 → f22 sF7 sF2 (λ x13 → f3453 sF6 (λ x14 → f99 (λ x15 → x1 (trans {A = zs0} x15 (trans {A = zs0} x14 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x18 → zf2 sF2 x18) (sym {A = zs0} x15)) (trans {A = zs0} (sym {A = zs0} x13) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x21 → zf2 sF7 x21) (trans {A = zs0} (sym {A = zs0} x8) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x26 → zf2 x26 sF2) x7) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x24 → zf2 sF8 x24) x9) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x23 → zf2 sF8 x23) (sym {A = zs0} x10)) x11)))))) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x27 → zf2 sF7 x27) (sym {A = zs0} x5)) (trans {A = zs0} x4 (trans {A = zs0} x12 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x28 → zf2 sF2 x28) (sym {A = zs0} x3)) (trans {A = zs0} (sym {A = zs0} x2) x3))))))))))))))))))))))))) λ f3968 →
  letp {(sF1 ≡ zf2 sF5 (zf14 sF0) → R) → R} (λ x1 → f105 sF0 (λ x2 → f22 (zf14 sF0) (zf4 sF4) (λ x3 → x1 (trans {A = zs0} x2 x3)))) λ f270 →
  letp {(x0 : zs0) → (zf2 sF2 x0 ≡ zf2 sF2 (zf2 sF5 x0) → R) → R} (λ x0 x2 → f56 sF2 sF5 x0 (λ x3 → f810 sF4 (λ x4 → x2 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x5 → zf2 x5 x0) x4) (sym {A = zs0} x3))))) λ f3454 →
  letp {(sF7 ≡ zf2 zf13 sF2 → R) → R} (λ x1 → f56 sF5 (zf14 sF0) sF7 (λ x2 → f270 (λ x3 → f23 sF7 (λ x4 → f22 (zf14 sF0) sF7 (λ x5 → f3455 (zf14 sF0) (λ x6 → f56 zf13 sF5 (zf14 sF0) (λ x7 → f22 sF5 zf13 (λ x8 → f270 (λ x9 → f22 zf13 (zf4 (zf1 zf0)) (λ x10 → f23 zf13 (λ x11 → f22 sF2 zf13 (λ x12 → f22 (zf2 sF5 zf13) sF2 (λ x13 → f56 sF5 zf13 sF2 (λ x14 → f3454 zf13 (λ x15 → f22 sF2 zf13 (λ x16 → x1 (trans {A = zs0} (sym {A = zs0} x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x31 → zf2 x31 sF7) x3) (trans {A = zs0} (sym {A = zs0} x2) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x29 → zf2 sF5 x29) x5) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x21 → zf2 sF5 x21) (trans {A = zs0} (sym {A = zs0} x6) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x23 → zf2 sF2 x23) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x27 → zf2 x27 (zf14 sF0)) (trans {A = zs0} (sym {A = zs0} refl) x8)) (trans {A = zs0} (sym {A = zs0} x7) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x26 → zf2 zf13 x26) (sym {A = zs0} x9)) (trans {A = zs0} x10 x11))))) x12))) (trans {A = zs0} x14 (trans {A = zs0} x13 (trans {A = zs0} (sym {A = zs0} x15) x16)))))))))))))))))))))))) λ f3545 →
  letp {(sF7 ≡ zf2 sF5 sF7 → R) → R} (λ x1 → f3455 sF5 (λ x2 → f22 sF6 sF5 (λ x3 → f3454 sF6 (λ x4 → f22 sF7 sF5 (λ x5 → f99 (λ x6 → x1 (trans {A = zs0} x6 (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x10 → zf2 sF2 x10) (sym {A = zs0} x3)) (trans {A = zs0} x2 x5)))))))))) λ f3692 →
  letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf3 x0 (zf3 x1 x2) ≡ zf3 (zf3 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f17 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f52 →
  letp {(x0 : zs0) → (zf4 zf0 ≡ zf3 (zf5 x0) x0 → R) → R} (λ x0 x1 → f20 x0 (λ x2 → x1 (sym x2))) λ f55 →
  letp {(x0 : zs0) → (zf5 (zf12 x0) ≡ zf12 (zf5 x0) → R) → R} (λ x0 x1 → f5 x0 (λ x2 → x1 (sym x2))) λ f40 →
  letp {(x0 : zs0) → (sF2 ≡ zf3 x0 (zf5 x0) → R) → R} (λ x0 x2 → f18 (zf5 x0) x0 (λ x3 → f55 x0 (λ x4 → x2 (trans {A = zs0} x4 x3)))) λ f154 →
  letp {(x0 : zs0) → (x1 : zs0) → (sF2 ≡ zf3 x0 (zf3 x1 (zf5 (zf3 x0 x1))) → R) → R} (λ x0 x1 x3 → f154 (zf3 x0 x1) (λ x4 → f52 x0 x1 (zf5 (zf3 x0 x1)) (λ x5 → x3 (trans {A = zs0} x4 (sym {A = zs0} x5))))) λ f2010 →
  letp {(x0 : zs0) → (zf3 x0 sF2 ≡ x0 → R) → R} (λ x0 x2 → f19 x0 (λ x3 → f18 sF2 x0 (λ x4 → x2 (trans {A = zs0} (sym {A = zs0} x4) x3)))) λ f134 →
  letp {R} (f6 sF9 (λ x0 → f3968 (λ x1 → f8 zf0 (λ x2 → f56 (zf4 (zf1 (zf1 zf0))) zf13 (zf4 zf0) (λ x3 → f3545 (λ x4 → f3692 (λ x5 → f52 sF12 (zf12 sF9) (zf3 zf13 (zf5 (zf3 (zf12 sF9) zf13))) (λ x6 → f55 (zf12 sF9) (λ x7 → f40 sF9 (λ x8 → f18 (zf12 (zf5 sF9)) (zf12 sF9) (λ x9 → f18 (zf12 sF9) (zf12 sF10) (λ x10 → f19 (zf3 zf13 (zf5 (zf3 (zf12 sF9) zf13))) (λ x11 → f2010 (zf12 sF9) zf13 (λ x12 → f18 sF12 sF2 (λ x13 → f19 sF12 (λ x14 → f3968 (λ x15 → f52 (zf5 (zf12 sF7)) (zf5 (zf5 (zf12 sF7))) (zf3 zf13 (zf5 (zf3 (zf5 (zf5 (zf12 sF7))) zf13))) (λ x16 → f154 (zf5 (zf12 sF7)) (λ x17 → f19 (zf3 zf13 (zf5 (zf3 (zf5 (zf5 (zf12 sF7))) zf13))) (λ x18 → f2010 (zf5 (zf5 (zf12 sF7))) zf13 (λ x19 → f134 (zf5 (zf12 sF7)) (λ x20 → f52 (zf5 (zf12 sF7)) (zf12 sF7) (zf5 (zf5 (zf12 sF7))) (λ x21 → f55 (zf12 sF7) (λ x22 → f19 (zf5 (zf5 (zf12 sF7))) (λ x23 → f18 (zf3 (zf12 sF7) (zf5 (zf5 (zf12 sF7)))) (zf5 (zf12 sF7)) (λ x24 → f52 (zf12 sF7) (zf5 (zf5 (zf12 sF7))) (zf5 (zf12 sF7)) (λ x25 → f55 (zf5 (zf12 sF7)) (λ x26 → f134 (zf12 sF7) (λ x27 → f40 sF7 (λ x28 → f40 (zf2 sF5 (zf2 zf13 sF2)) (λ x29 → f7 zf0 (λ x30 → f56 (zf4 (zf1 (zf1 zf0))) zf13 (zf4 zf0) (λ x31 → f134 (zf5 sF2) (λ x32 → f55 sF2 (λ x33 → f3545 (λ x34 → f3692 (λ x35 → f30 (trans {A = zs1} refl (trans {A = zs1} (cong {A = zs0} {B = zs1} (λ x66 → zf6 x66 sF12) (trans {A = zs0} x0 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x71 → zf11 x71) (sym {A = zs0} x1)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x68 → zf11 x68) x5) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x69 → zf11 (zf2 sF5 x69)) x4) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x70 → zf11 x70) x3) x2)))))) (cong {A = zs0} {B = zs1} (λ x36 → zf6 sF1 x36) (trans {A = zs0} (sym {A = zs0} x14) (trans {A = zs0} (sym {A = zs0} x13) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x60 → zf3 sF12 x60) x12) (trans {A = zs0} x6 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x62 → zf3 x62 (zf3 zf13 (zf5 (zf3 (zf12 sF9) zf13)))) (trans {A = zs0} (sym {A = zs0} x10) (trans {A = zs0} (sym {A = zs0} x9) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x65 → zf3 x65 (zf12 sF9)) (sym {A = zs0} x8)) (sym {A = zs0} x7))))) (trans {A = zs0} x11 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x57 → zf3 zf13 (zf5 (zf3 (zf12 x57) zf13))) (sym {A = zs0} x15)) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x46 → zf3 zf13 (zf5 (zf3 x46 zf13))) (trans {A = zs0} (sym {A = zs0} x27) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x48 → zf3 (zf12 sF7) x48) x26) (trans {A = zs0} x25 (trans {A = zs0} x24 (trans {A = zs0} x21 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x52 → zf3 x52 (zf5 (zf5 (zf12 sF7)))) (sym {A = zs0} x22)) x23))))))) (trans {A = zs0} (sym {A = zs0} x18) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x56 → zf3 x56 (zf3 zf13 (zf5 (zf3 (zf5 (zf5 (zf12 sF7))) zf13)))) x17) (trans {A = zs0} (sym {A = zs0} x16) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x54 → zf3 (zf5 (zf12 sF7)) x54) (sym {A = zs0} x19)) (trans {A = zs0} x20 (trans {A = zs0} x28 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x38 → zf12 (zf5 x38)) x35) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x39 → zf12 (zf5 (zf2 sF5 x39))) x34) (trans {A = zs0} (sym {A = zs0} x29) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x42 → zf5 x42) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x43 → zf12 x43) x31) x30)) (trans {A = zs0} (sym {A = zs0} x32) (sym {A = zs0} x33)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) λ f4095 →
  f4095)
    (λ x0 h0 → h0 (za5 x0))  -- f6
    (λ x0 x1 x2 h0 → h0 (za20 x0 x1 x2))  -- f21
    (λ x0 x1 h0 → h0 (za2 x0 x1))  -- f3
    (λ x0 h0 → h0 (za24 x0))  -- f25
    (λ x0 x1 h0 → h0 (za21 x0 x1))  -- f22
    (λ x0 h0 → h0 (za3 x0))  -- f4
    (λ x0 h0 → h0 (za22 x0))  -- f23
    (λ x0 h0 → h0 (za7 x0))  -- f8
    (λ x0 x1 x2 h0 → h0 (za16 x0 x1 x2))  -- f17
    (λ x0 h0 → h0 (za19 x0))  -- f20
    (λ x0 h0 → h0 (za4 x0))  -- f5
    (λ x0 x1 h0 → h0 (za17 x0 x1))  -- f18
    (λ x0 h0 → h0 (za18 x0))  -- f19
    (λ x0 h0 → h0 (za6 x0))  -- f7
    (λ g → g)  -- f30

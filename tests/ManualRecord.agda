-- The manual path (see ../examples/Manual.agda) for a hole inside a
-- clause, in a module that opens a record: x and y are bound by the
-- clause, so they are constants of the problem (zf3, zf4), and the
-- hypothesis e is a hint (za0) like the record's fields.  The pasted proof can sit inside the
-- module, or anywhere else: its type mentions only the opaque names.
module ManualRecord where

open import Relation.Binary.PropositionalEquality
open import Problem

record Grp : Set₁ where
  infixl 6 _∙_
  field
    V : Set
    ze : V
    _∙_ : V → V → V
    inv : V → V
    assoc : ∀ x y z → (x ∙ y) ∙ z ≡ x ∙ (y ∙ z)
    neutl : ∀ x → ze ∙ x ≡ x
    invl : ∀ x → inv x ∙ x ≡ ze

module Record (G : Grp) where
  open Grp G

  -- was:  comm-ze x y e = vampire-problem (e ∷ neutl ∷ invl ∷ assoc ∷ [])
  comm-ze-proof : (zs0 : Set) → (zf0 : zs0 → zs0 → zs0) → (zf1 : zs0 → zs0) → (zf2 : zs0) → (zf3 : zs0) → (zf4 : zs0) → (za0 : (zf0 zf3 zf4) ≡ zf2) → (za1 : ∀ (zb0 : zs0) → (zf0 zf2 zb0) ≡ zb0) → (za2 : ∀ (zb0 : zs0) → (zf0 (zf1 zb0) zb0) ≡ zf2) → (za3 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf0 (zf0 zb0 zb1) zb2) ≡ (zf0 zb0 (zf0 zb1 zb2))) → (zf0 zf4 zf3) ≡ zf2
  comm-ze-proof zs0 zf0 zf1 zf2 zf3 zf4 za0 za1 za2 za3 =
    (λ {R : Set}
          (f3 : (x0 : zs0) → (zf0 (zf1 x0) x0 ≡ zf2 → R) → R)
          (f4 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 (zf0 x0 x1) x2 ≡ zf0 x0 (zf0 x1 x2) → R) → R)
          (f2 : (x0 : zs0) → (zf0 zf2 x0 ≡ x0 → R) → R)
          (f1 : (zf0 zf3 zf4 ≡ zf2 → R) → R)
          (f6 : zf0 zf4 zf3 ≡ zf2 → R) →
      letp {(x0 : zs0) → (zf2 ≡ zf0 (zf1 x0) x0 → R) → R} (λ x0 x1 → f3 x0 (λ x2 → x1 (sym x2))) λ f10 →
      letp {(x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 x0 (zf0 x1 x2) ≡ zf0 (zf0 x0 x1) x2 → R) → R} (λ x0 x1 x2 x3 → f4 x0 x1 x2 (λ x4 → x3 (sym x4))) λ f11 →
      letp {R} (f10 zf3 (λ x0 → f11 (zf1 zf3) zf3 (zf0 zf4 zf3) (λ x1 → f10 zf3 (λ x2 → f2 (zf0 zf4 zf3) (λ x3 → f11 zf3 zf4 zf3 (λ x4 → f1 (λ x5 → f2 zf3 (λ x6 → f6 (trans {A = zs0} (sym {A = zs0} x3) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x12 → zf0 x12 (zf0 zf4 zf3)) x2) (trans {A = zs0} (sym {A = zs0} x1) (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x8 → zf0 (zf1 zf3) x8) (trans {A = zs0} x4 (trans {A = zs0} (cong {A = zs0} {B = zs0} (λ x10 → zf0 x10 zf3) x5) x6))) (sym {A = zs0} x0))))))))))))) λ f65 →
      f65)
        (λ x0 h0 → h0 (za2 x0))  -- f3
        (λ x0 x1 x2 h0 → h0 (za3 x0 x1 x2))  -- f4
        (λ x0 h0 → h0 (za1 x0))  -- f2
        (λ h0 → h0 (za0))  -- f1
        (λ g → g)  -- f6

  comm-ze : ∀ x y → x ∙ y ≡ ze → y ∙ x ≡ ze
  comm-ze x y e = apply-proof comm-ze-proof (e ∷ neutl ∷ invl ∷ assoc ∷ [])

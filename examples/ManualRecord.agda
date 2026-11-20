-- The manual path (see Manual) for a hole inside a clause, in a module
-- that opens a record: x and y are bound by the clause, so they are
-- constants of the problem (zf3, zf4), and the hypothesis e is a hint
-- (za0) like the record's fields.  The pasted proof can sit inside the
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
      let
        f10 : (x0 : zs0) → (zf2 ≡ zf0 (zf1 x0) x0 → R) → R
        f10 = λ x0 h0 → f3 x0 (λ h1 → h0 (sym h1))
        f11 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 x0 (zf0 x1 x2) ≡ zf0 (zf0 x0 x1) x2 → R) → R
        f11 = λ x0 x1 x2 h0 → f4 x0 x1 x2 (λ h1 → h0 (sym h1))
        f65 : R
        f65 = f10 zf3 (λ h0 → f11 (zf1 zf3) zf3 (zf0 zf4 zf3) (λ h1 → f10 zf3 (λ h2 → f2 (zf0 zf4 zf3) (λ h3 → f11 zf3 zf4 zf3 (λ h4 → f1 (λ h5 → f2 zf3 (λ h6 → f6 (trans (sym h3) (trans (cong (λ x5 → zf0 x5 (zf0 zf4 zf3)) h2) (trans (sym h1) (trans (cong (λ x1 → zf0 (zf1 zf3) x1) (trans h4 (trans (cong (λ x3 → zf0 x3 zf3) h5) h6))) (sym h0))))))))))))
      in f65)
        (λ x0 h0 → h0 (za2 x0))  -- f3
        (λ x0 x1 x2 h0 → h0 (za3 x0 x1 x2))  -- f4
        (λ x0 h0 → h0 (za1 x0))  -- f2
        (λ h0 → h0 (za0))  -- f1
        (λ g → g)  -- f6

  comm-ze : ∀ x y → x ∙ y ≡ ze → y ∙ x ≡ ze
  comm-ze x y e = apply-proof comm-ze-proof (e ∷ neutl ∷ invl ∷ assoc ∷ [])

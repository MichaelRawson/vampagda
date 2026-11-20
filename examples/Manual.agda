-- The manual path, without --allow-exec: Problem instead of Vampire, and
-- the provers run by hand.
--
-- 1. Write vampire-problem where by-vampire would go:
--
--      ze-uniq = vampire-problem (neutl ∷ negl ∷ assoc ∷ [])
--
--    Checking fails with the SMT problem, the terms its names stand for,
--    and the steps: save the lines that start with (declare or (assert as
--    problem.smt2, run
--
--      vampire --input_syntax smtlib2 -p tptp problem.smt2 | ising --optimise vampire agda_term
--
--    and paste the output, indented, under the two lines that the message
--    gives for a definition (here renamed from proof to ze-uniq-proof),
--    above the lemma.
-- 2. Replace vampire-problem by apply-proof, with the same hints.
--
-- The proof mentions only the opaque names of the problem (zs0 = V,
-- zf0 = _+_, …, za0 = neutl, …), so it can live anywhere in scope;
-- apply-proof gives it the terms these names stand for.
module Manual where

open import Relation.Binary.PropositionalEquality
open import Problem

postulate
  V     : Set
  ze    : V
  _+_   : V → V → V
  -_    : V → V

  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl  : ∀ u → (- u) + u ≡ ze

-- pasted: the two lines from the message, then the output of isinglass
-- indented
ze-uniq-proof : (zs0 : Set) → (zf0 : zs0 → zs0 → zs0) → (zf1 : zs0 → zs0) → (zf2 : zs0) → (za0 : ∀ (zb0 : zs0) → (zf0 zf2 zb0) ≡ zb0) → (za1 : ∀ (zb0 : zs0) → (zf0 (zf1 zb0) zb0) ≡ zf2) → (za2 : ∀ (zb0 : zs0) (zb1 : zs0) (zb2 : zs0) → (zf0 (zf0 zb0 zb1) zb2) ≡ (zf0 zb0 (zf0 zb1 zb2))) → (zk0 : zs0) → (zk1 : zs0) → (zh0 : (zf0 zk0 zk1) ≡ zk1) → zk0 ≡ zf2
ze-uniq-proof zs0 zf0 zf1 zf2 za0 za1 za2 zk0 zk1 zh0 =
  (λ {R : Set}
        (f3 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 (zf0 x0 x1) x2 ≡ zf0 x0 (zf0 x1 x2) → R) → R)
        (f4 : (zf0 zk0 zk1 ≡ zk1 → R) → R)
        (f2 : (x0 : zs0) → (zf0 (zf1 x0) x0 ≡ zf2 → R) → R)
        (f1 : (x0 : zs0) → (zf0 zf2 x0 ≡ x0 → R) → R)
        (f6 : zk0 ≡ zf2 → R) →
    let
      f10 : (x0 : zs0) → (x1 : zs0) → (x2 : zs0) → (zf0 x0 (zf0 x1 x2) ≡ zf0 (zf0 x0 x1) x2 → R) → R
      f10 = λ x0 x1 x2 h0 → f3 x0 x1 x2 (λ h1 → h0 (sym h1))
      f9 : (x0 : zs0) → (zf2 ≡ zf0 (zf1 x0) x0 → R) → R
      f9 = λ x0 h0 → f2 x0 (λ h1 → h0 (sym h1))
      f17 : (x0 : zs0) → (x1 : zs0) → (zf0 (zf1 x0) (zf0 x0 x1) ≡ x1 → R) → R
      f17 = λ x0 x1 h0 → f10 (zf1 x0) x0 x1 (λ h1 → f9 x0 (λ h2 → f1 x1 (λ h3 → h0 (trans h1 (trans (cong (λ x3 → zf0 x3 x1) (sym h2)) h3)))))
      f22 : (x0 : zs0) → (x1 : zs0) → (zf0 x1 x0 ≡ zf0 (zf1 (zf1 x1)) x0 → R) → R
      f22 = λ x0 x1 h0 → f17 (zf1 x1) (zf0 x1 x0) (λ h1 → f17 x1 x0 (λ h2 → h0 (trans (sym h1) (cong (λ x2 → zf0 (zf1 (zf1 x1)) x2) h2))))
      f93 : R
      f93 = f10 zk0 zk1 (zf1 zk1) (λ h0 → f4 (λ h1 → f9 (zf1 zk1) (λ h2 → f22 (zf1 zk1) zk1 (λ h3 → f17 (zf1 zk0) zk0 (λ h4 → f9 zk0 (λ h5 → f22 zf2 zk0 (λ h6 → f6 (trans (sym h4) (trans (cong (λ x2 → zf0 (zf1 (zf1 zk0)) x2) (sym h5)) (trans (sym h6) (trans (cong (λ x3 → zf0 zk0 x3) (trans h2 (sym h3))) (trans h0 (trans (cong (λ x5 → zf0 x5 (zf1 zk1)) h1) (trans h3 (sym h2)))))))))))))))
    in f93)
      (λ x0 x1 x2 h0 → h0 (za2 x0 x1 x2))  -- f3
      (λ h0 → h0 (zh0))  -- f4
      (λ x0 h0 → h0 (za1 x0))  -- f2
      (λ x0 h0 → h0 (za0 x0))  -- f1
      (λ g → g)  -- f6

-- the neutral element is unique
ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
ze-uniq = apply-proof ze-uniq-proof (neutl ∷ negl ∷ assoc ∷ [])

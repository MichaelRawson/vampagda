open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.String using (String)
open import Data.List
open import Extract
open import Smt

open import vec

ze-uniq : ∀ u v → (e : u + v ≡ v) → u ≡ ze


ze-uniq-v : String
ze-uniq-v = print-prog  (kty V ∷ kfun-ty _+_ ∷ kfun-ty -_ ∷ kfun-ty ze ∷ kthm neutl
                         ∷ kthm negl  ∷ kthm assoc ∷ kgoal ze-uniq ∷ [])

ze-uniq u v e = ?

{-
ze-uniq u v e = vampagda-f93 where
  vampagda-f1 : ∀ (x0 : vec.V) → (vec._+_ vec.ze x0) ≡ x0
  vampagda-f1 x0 = (vec.neutl x0)
  vampagda-f2 : ∀ (x0 : vec.V) → (vec._+_ (vec.-_ x0) x0) ≡ vec.ze
  vampagda-f2 x0 = (vec.negl x0)
  vampagda-f3 : ∀ (x0 : vec.V) (x1 : vec.V) (x2 : vec.V) → (vec._+_ (vec._+_ x0 x1) x2) ≡ (vec._+_ x0 (vec._+_ x1 x2))
  vampagda-f3 x0 x1 x2 = (vec.assoc x0 x1 x2)
  vampagda-f4 : (vec._+_ u v) ≡ v
  vampagda-f4 = e
  vampagda-f6 : u ≡ vec.ze → u ≡ vec.ze
  vampagda-f6 l0 = l0
  vampagda-f7 : vec.ze ≡ u → u ≡ vec.ze
  vampagda-f7 l0 = (vampagda-f6 (sym l0))
  vampagda-f8 : ∀ (x0 : vec.V) → (vec._+_ vec.ze x0) ≡ x0
  vampagda-f8 x0 = (vampagda-f1 x0)
  vampagda-f9 : ∀ (x0 : vec.V) → vec.ze ≡ (vec._+_ (vec.-_ x0) x0)
  vampagda-f9 x0 = (sym (vampagda-f2 x0))
  vampagda-f10 : ∀ (x0 : vec.V) (x1 : vec.V) (x2 : vec.V) → (vec._+_ x1 (vec._+_ x2 x0)) ≡ (vec._+_ (vec._+_ x1 x2) x0)
  vampagda-f10 x0 x1 x2 = (sym (vampagda-f3 x1 x2 x0))
  vampagda-f11 : v ≡ (vec._+_ u v)
  vampagda-f11 = (sym vampagda-f4)
  vampagda-f12 : vec.ze ≡ u → u ≡ vec.ze
  vampagda-f12 l0 = (vampagda-f7 l0)
  vampagda-f14 : ∀ (x0 : vec.V) (x1 : vec.V) → (vec._+_ (vec.-_ x0) (vec._+_ x0 x1)) ≡ (vec._+_ vec.ze x1)
  vampagda-f14 x0 x1 = (trans (vampagda-f10 x1 (vec.-_ x0) x0) (cong (λ ❌ → (vec._+_ ❌ x1)) (sym (vampagda-f9 x0))))
  vampagda-f16 : ∀ (x0 : vec.V) → (vec._+_ v x0) ≡ (vec._+_ u (vec._+_ v x0))
  vampagda-f16 x0 = (trans (cong (λ ❌ → (vec._+_ ❌ x0)) vampagda-f11) (sym (vampagda-f10 x0 u v)))
  vampagda-f17 : ∀ (x0 : vec.V) (x1 : vec.V) → (vec._+_ (vec.-_ x0) (vec._+_ x0 x1)) ≡ x1
  vampagda-f17 x0 x1 = (trans (vampagda-f14 x0 x1) (vampagda-f8 x1))
  vampagda-f21 : ∀ (x0 : vec.V) → (vec._+_ (vec.-_ (vec.-_ x0)) vec.ze) ≡ x0
  vampagda-f21 x0 = (trans (cong (λ ❌ → (vec._+_ (vec.-_ (vec.-_ x0)) ❌)) (vampagda-f9 x0)) (vampagda-f17 (vec.-_ x0) x0))
  vampagda-f22 : ∀ (x0 : vec.V) (x1 : vec.V) → (vec._+_ x1 x0) ≡ (vec._+_ (vec.-_ (vec.-_ x1)) x0)
  vampagda-f22 x0 x1 = (trans (sym (vampagda-f17 (vec.-_ x1) (vec._+_ x1 x0))) (cong (λ ❌ → (vec._+_ (vec.-_ (vec.-_ x1)) ❌)) (vampagda-f17 x1 x0)))
  vampagda-f27 : ∀ (x0 : vec.V) → (vec._+_ x0 vec.ze) ≡ x0
  vampagda-f27 x0 = (trans (vampagda-f22 vec.ze x0) (vampagda-f21 x0))
  vampagda-f56 : ∀ (x0 : vec.V) → vec.ze ≡ (vec._+_ x0 (vec.-_ x0))
  vampagda-f56 x0 = (trans (vampagda-f9 (vec.-_ x0)) (sym (vampagda-f22 (vec.-_ x0) x0)))
  vampagda-f87 : vec.ze ≡ (vec._+_ u vec.ze)
  vampagda-f87 = (trans (trans (cong (λ ❌ → ❌) (vampagda-f56 v)) (vampagda-f16 (vec.-_ v))) (cong (λ ❌ → (vec._+_ u ❌)) (sym (vampagda-f56 v))))
  vampagda-f88 : vec.ze ≡ u
  vampagda-f88 = (trans vampagda-f87 (vampagda-f27 u))
  vampagda-f93 : u ≡ vec.ze
  vampagda-f93 = (vampagda-f12 vampagda-f88)
-}

module complex.properties where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Function hiding (LeftInverse)

open import complex.defs
import Algebra.Definitions as AlgebraDefinitions
open AlgebraDefinitions {A = ℂ} _≡_


+ᶜ-assoc : Associative _+ᶜ_
+ᶜ-assoc = M.+ᶜ-assoc where import complex.c-plus-assoc as M

+ᶜ-comm : Commutative _+ᶜ_
+ᶜ-comm = M.+ᶜ-comm where import complex.c-plus-comm as M

+ᶜ-idl : LeftIdentity 𝟘ᶜ _+ᶜ_
+ᶜ-idl = M.+ᶜ-idl where import complex.c-plus-idl as M

+ᶜ-linv : LeftInverse 𝟘ᶜ -ᶜ_ _+ᶜ_
+ᶜ-linv = M.+ᶜ-linv where import complex.c-plus-linv as M

*ᶜ-assoc : Associative _*ᶜ_
*ᶜ-assoc = M.*ᶜ-assoc where import complex.c-mul-assoc as M

*ᶜ-comm : Commutative _*ᶜ_
*ᶜ-comm = M.*ᶜ-comm where import complex.c-mul-comm as M

*ᶜ-idl : LeftIdentity 𝟙ᶜ _*ᶜ_
*ᶜ-idl = M.*ᶜ-idl where import complex.c-mul-idl as M

*ᶜ-+ᶜ-distl : _*ᶜ_ DistributesOverˡ _+ᶜ_
*ᶜ-+ᶜ-distl = M.*ᶜ-+ᶜ-distl where import complex.c-mul-plus-distl as M

ωᶜ-x-0 : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
ωᶜ-x-0 = M.ωᶜ-x-0 where import complex.o-n-zero as M

ωᶜ-x-yx : ∀ x y → -ωᶜ x ((1 ℕ.+ x) ℕ.* y) ≡ 𝟙ᶜ
ωᶜ-x-yx = M.ωᶜ-x-yx where import complex.o-x-yx as M

-- One hole is left due to definition_fodling
--ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
--ωᶜ-xy-xk = M.ωᶜ-xy-xk where import complex.o-xy-xk as M

-- Several holes are left due to term_algebras_positive_injectivity_
--ωᶜ-x-y+z : ∀ x y z → -ωᶜ x (y ℕ.+ z) ≡ -ωᶜ x y *ᶜ -ωᶜ x z
--ωᶜ-x-y+z = M.ωᶜ-x-y+z where import complex.o-x-ypz as M


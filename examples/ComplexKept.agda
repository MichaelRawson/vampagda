-- Complex.agda with its proofs kept (tools/keep-proofs.py): each law
-- applies Vampire's proof, translated by isinglass, from a module under
-- VampireProofs/ComplexKept, so neither the provers nor --allow-exec are
-- needed.
module ComplexKept where

open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ

-- the real numbers, as far as we need them
record Reals : Set₁ where
  infixl 6 _+_
  infixl 7 _*_
  infix 8 -_
  field
    ℝ : Set
    _+_ _*_ : ℝ → ℝ → ℝ
    -_ : ℝ → ℝ
    fromℕ : ℕ → ℝ

    +-assoc : ∀ x y z → (x + y) + z ≡ x + (y + z)
    +-comm : ∀ x y → x + y ≡ y + x
    +-idl : ∀ x → fromℕ 0 + x ≡ x
    +-inv : ∀ x → (- x) + x ≡ fromℕ 0
    *-assoc : ∀ x y z → (x * y) * z ≡ x * (y * z)
    *-comm : ∀ x y → x * y ≡ y * x
    *-idl : ∀ x → fromℕ 1 * x ≡ x
    *-distl : ∀ x y z → x * (y + z) ≡ x * y + x * z

    -- the naturals among the reals
    fromℕ-inj : ∀ m n → fromℕ m ≡ fromℕ n → m ≡ n
    fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≡ fromℕ m + fromℕ n
    fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≡ fromℕ m * fromℕ n

    -- inv n is 1 / (1 + n)
    inv : ℕ → ℝ
    inv-mul : ∀ n → fromℕ (suc n) * inv n ≡ fromℕ 1

    π : ℝ
    sin cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡ cos x
    sin[2πn] : ∀ n → sin (fromℕ 2 * π * fromℕ n) ≡ fromℕ 0
    cos[2πn] : ∀ n → cos (fromℕ 2 * π * fromℕ n) ≡ fromℕ 1
    sin[x+y] : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y] : ∀ x y → cos (x + y) ≡ cos x * cos y + - (sin x * sin y)

-- the complex numbers: their operations, roots of unity (-ωᶜ n k is
-- e^(-2πik/(1+n))), and laws
record Complex : Set₁ where
  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_
  field
    ℂ : Set
    𝟘ᶜ 𝟙ᶜ : ℂ
    _+ᶜ_ _*ᶜ_ : ℂ → ℂ → ℂ
    -ᶜ_ : ℂ → ℂ
    -ωᶜ : ℕ → ℕ → ℂ

    +ᶜ-assoc : ∀ a b c → (a +ᶜ b) +ᶜ c ≡ a +ᶜ (b +ᶜ c)
    +ᶜ-comm : ∀ a b → a +ᶜ b ≡ b +ᶜ a
    +ᶜ-idl : ∀ a → 𝟘ᶜ +ᶜ a ≡ a
    +ᶜ-inv : ∀ a → (-ᶜ a) +ᶜ a ≡ 𝟘ᶜ
    *ᶜ-comm : ∀ a b → a *ᶜ b ≡ b *ᶜ a
    *ᶜ-idl : ∀ a → 𝟙ᶜ *ᶜ a ≡ a
    *ᶜ-distl : ∀ a b c → a *ᶜ (b +ᶜ c) ≡ a *ᶜ b +ᶜ a *ᶜ c
    *ᶜ-assoc : ∀ a b c → (a *ᶜ b) *ᶜ c ≡ a *ᶜ (b *ᶜ c)

    ωᶜ-x-0 : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
    ωᶜ-x-yx : ∀ x y → -ωᶜ x ((1 ℕ.+ x) ℕ.* y) ≡ 𝟙ᶜ
    ωᶜ-xy-xk : ∀ x y k → -ωᶜ (x ℕ.+ y ℕ.+ x ℕ.* y) ((1 ℕ.+ x) ℕ.* k) ≡ -ωᶜ y k
    ωᶜ-x-y+z : ∀ x y z → -ωᶜ x (y ℕ.+ z) ≡ -ωᶜ x y *ᶜ -ωᶜ x z

module Construction (R : Reals) where
  open Reals R

  -- without η: Agda would contract re a + im a i to a, also in the type of
  -- ℂ-η below, and Vampire must be told of η as a hint
  record ℂ : Set where
    no-eta-equality
    pattern
    constructor _+_i
    field re im : ℝ
  open ℂ

  𝟘ᶜ 𝟙ᶜ : ℂ
  𝟘ᶜ = fromℕ 0 + fromℕ 0 i
  𝟙ᶜ = fromℕ 1 + fromℕ 0 i

  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_

  _+ᶜ_ : ℂ → ℂ → ℂ
  a +ᶜ b = (re a + re b) + (im a + im b) i

  -ᶜ_ : ℂ → ℂ
  -ᶜ a = (- re a) + (- im a) i

  _*ᶜ_ : ℂ → ℂ → ℂ
  a *ᶜ b = (re a * re b + - (im a * im b)) + (re a * im b + im a * re b) i

  e^i_ : ℝ → ℂ
  e^i x = cos x + sin x i

  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- (fromℕ 2 * π * fromℕ k * inv n))

  -- a complex number is the pair of its parts
  ℂ-η : ∀ a → a ≡ re a + im a i
  ℂ-η (x + y i) = refl

  -- distributivity on the right: given to Vampire, it proves *ᶜ-assoc at
  -- once, rather than in about 20 s
  *-distr : ∀ x y z → (y + z) * x ≡ y * x + z * x
  *-distr = λ zk0 zk1 zk2 → M.proof (Reals.ℝ R) ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1 zk2
    where import VampireProofs.ComplexKept.Construction.*-distr as M

  complex : Complex
  complex = record
    { ℂ = ℂ ; 𝟘ᶜ = 𝟘ᶜ ; 𝟙ᶜ = 𝟙ᶜ ; _+ᶜ_ = _+ᶜ_ ; _*ᶜ_ = _*ᶜ_ ; -ᶜ_ = -ᶜ_ ; -ωᶜ = -ωᶜ
    ; +ᶜ-assoc = λ zk0 zk1 zk2 → M-+ᶜ-assoc.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1 zk2
    ; +ᶜ-comm = λ zk0 zk1 → M-+ᶜ-comm.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1
    ; +ᶜ-idl = λ zk0 → M-+ᶜ-idl.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im ℂ-η (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0
    ; +ᶜ-inv = λ zk0 → M-+ᶜ-inv.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0
    ; *ᶜ-comm = λ zk0 zk1 → M-*ᶜ-comm.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1
    ; *ᶜ-idl = λ zk0 → M-*ᶜ-idl.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im ℂ-η (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0
    ; *ᶜ-distl = λ zk0 zk1 zk2 → M-*ᶜ-distl.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1 zk2
    ; *ᶜ-assoc = λ zk0 zk1 zk2 → M-*ᶜ-assoc.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) (Reals._*_ R) (Reals._+_ R) (Reals.fromℕ R) (Reals.- R) _+_i re im *-distr (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) zk0 zk1 zk2
    ; ωᶜ-x-0 = λ zk0 → M-ωᶜ-x-0.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) ℕ._*_ ℕ._+_ (Reals.cos R) (Reals._+_ R) (Reals._*_ R) (Reals.- R) (Reals.sin R) (Reals.fromℕ R) (Reals.π R) (Reals.inv R) _+_i (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) *-distr (Reals.fromℕ-inj R) (Reals.fromℕ-+ R) (Reals.fromℕ-* R) (Reals.inv-mul R) (Reals.sin[-x] R) (Reals.cos[-x] R) (Reals.sin[2πn] R) (Reals.cos[2πn] R) (Reals.sin[x+y] R) (Reals.cos[x+y] R) ℕₚ.*-distribˡ-+ ℕₚ.+-comm ℕₚ.+-assoc ℕₚ.*-identityʳ (λ m → refl) (λ n m → refl) (λ m → refl) (λ n m → refl) zk0
    ; ωᶜ-x-yx = λ zk0 zk1 → M-ωᶜ-x-yx.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) ℕ._*_ ℕ._+_ (Reals.cos R) (Reals._+_ R) (Reals._*_ R) (Reals.- R) (Reals.sin R) (Reals.fromℕ R) (Reals.π R) (Reals.inv R) _+_i (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) *-distr (Reals.fromℕ-inj R) (Reals.fromℕ-+ R) (Reals.fromℕ-* R) (Reals.inv-mul R) (Reals.sin[-x] R) (Reals.cos[-x] R) (Reals.sin[2πn] R) (Reals.cos[2πn] R) (Reals.sin[x+y] R) (Reals.cos[x+y] R) ℕₚ.*-distribˡ-+ ℕₚ.+-comm ℕₚ.+-assoc ℕₚ.*-identityʳ (λ m → refl) (λ n m → refl) (λ m → refl) (λ n m → refl) zk0 zk1
    ; ωᶜ-xy-xk = λ zk0 zk1 zk2 → M-ωᶜ-xy-xk.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) ℕ._*_ ℕ._+_ (Reals.cos R) (Reals._+_ R) (Reals._*_ R) (Reals.- R) (Reals.sin R) (Reals.fromℕ R) (Reals.π R) (Reals.inv R) _+_i (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) *-distr (Reals.fromℕ-inj R) (Reals.fromℕ-+ R) (Reals.fromℕ-* R) (Reals.inv-mul R) (Reals.sin[-x] R) (Reals.cos[-x] R) (Reals.sin[2πn] R) (Reals.cos[2πn] R) (Reals.sin[x+y] R) (Reals.cos[x+y] R) ℕₚ.*-distribˡ-+ ℕₚ.+-comm ℕₚ.+-assoc ℕₚ.*-identityʳ (λ m → refl) (λ n m → refl) (λ m → refl) (λ n m → refl) zk0 zk1 zk2
    ; ωᶜ-x-y+z = λ zk0 zk1 zk2 → M-ωᶜ-x-y+z.proof (Reals.ℝ R) ℂ ℕ zero suc (λ { x0 x1 refl → refl }) (λ { x0 x1 refl → refl }) ℕ._*_ ℕ._+_ (Reals.cos R) (Reals._+_ R) (Reals._*_ R) (Reals.- R) (Reals.sin R) (Reals.fromℕ R) (Reals.π R) (Reals.inv R) _+_i (Reals.+-assoc R) (Reals.+-comm R) (Reals.+-idl R) (Reals.+-inv R) (Reals.*-assoc R) (Reals.*-comm R) (Reals.*-idl R) (Reals.*-distl R) *-distr (Reals.fromℕ-inj R) (Reals.fromℕ-+ R) (Reals.fromℕ-* R) (Reals.inv-mul R) (Reals.sin[-x] R) (Reals.cos[-x] R) (Reals.sin[2πn] R) (Reals.cos[2πn] R) (Reals.sin[x+y] R) (Reals.cos[x+y] R) ℕₚ.*-distribˡ-+ ℕₚ.+-comm ℕₚ.+-assoc ℕₚ.*-identityʳ (λ m → refl) (λ n m → refl) (λ m → refl) (λ n m → refl) zk0 zk1 zk2
    }
    where
      import VampireProofs.ComplexKept.Construction.+ᶜ-assoc as M-+ᶜ-assoc
      import VampireProofs.ComplexKept.Construction.+ᶜ-comm as M-+ᶜ-comm
      import VampireProofs.ComplexKept.Construction.+ᶜ-idl as M-+ᶜ-idl
      import VampireProofs.ComplexKept.Construction.+ᶜ-inv as M-+ᶜ-inv
      import VampireProofs.ComplexKept.Construction.*ᶜ-comm as M-*ᶜ-comm
      import VampireProofs.ComplexKept.Construction.*ᶜ-idl as M-*ᶜ-idl
      import VampireProofs.ComplexKept.Construction.*ᶜ-distl as M-*ᶜ-distl
      import VampireProofs.ComplexKept.Construction.*ᶜ-assoc as M-*ᶜ-assoc
      import VampireProofs.ComplexKept.Construction.ωᶜ-x-0 as M-ωᶜ-x-0
      import VampireProofs.ComplexKept.Construction.ωᶜ-x-yx as M-ωᶜ-x-yx
      import VampireProofs.ComplexKept.Construction.ωᶜ-xy-xk as M-ωᶜ-xy-xk
      import VampireProofs.ComplexKept.Construction.ωᶜ-x-y+z as M-ωᶜ-x-y+z

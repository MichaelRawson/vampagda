open import Data.Nat
open import Data.Nat.Properties
open import Data.Fin using (Fin; zero; suc)
open import Data.Empty
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary
open import Function

infixr 5 _⊡_
_⊡_ = trans

variable
  m n : ℕ
  X Y Z : Set

-- Symbolic expression in n variables
data E : ℕ → Set where
  var : Fin n → E n
  zero : E n
  suc : E n → E n
  plus : E n → E n → E n

-- Environment (snoc list) of X-es.
data Env (X : Set) : ℕ → Set where
  ε : Env X 0
  _▹_ : Env X n → X → Env X (1 + n)

lookup : Env X n → Fin n → X
lookup (ρ ▹ x) zero = x
lookup (ρ ▹ x) (suc i) = lookup ρ i

-- Interpretation of the expression, given the environment.
⟦_⟧ₑ : E n → Env ℕ n → ℕ
⟦ var x ⟧ₑ ρ = lookup ρ x
⟦ zero ⟧ₑ ρ = zero
⟦ suc t ⟧ₑ ρ = suc (⟦ t ⟧ₑ ρ)
⟦ plus t t₁ ⟧ₑ ρ = ⟦ t ⟧ₑ ρ + ⟦ t₁ ⟧ₑ ρ

variable
  x y z : E n

-- Substitution:
-- Given the environment of n expressions in m variables,
-- we can translate expression in n variables into expression
-- in m variables.
sub : Env (E m) n → E n → E m
sub ρ (var x) = lookup ρ x
sub ρ zero = zero
sub ρ (suc t) = suc (sub ρ t)
sub ρ (plus t t₁) = plus (sub ρ t) (sub ρ t₁)

-- Equality of interpeted expressions.
InterpEq : E n → E n → Set
InterpEq {n} a b = (ρ : Env ℕ n) → ⟦ a ⟧ₑ ρ ≡ ⟦ b ⟧ₑ ρ


-- Helper lemmas about substitution. 
sub-env : Env (E m) n → Env ℕ m → Env ℕ n
sub-env ε ρ = ε
sub-env (s ▹ x) ρ = sub-env s ρ ▹ ⟦ x ⟧ₑ ρ

lookup-comm : (s : Env (E m) n) (ρ : Env ℕ m)
            → ∀ x → ⟦ sub s (var x) ⟧ₑ ρ ≡ ⟦ var x ⟧ₑ (sub-env s ρ)
lookup-comm (s ▹ x) ρ zero = refl
lookup-comm (s ▹ _) ρ (suc x) = lookup-comm s ρ x

⟦⟧ₑ-sub : ∀ x → (s : Env (E m) n) (ρ : Env ℕ m) → ⟦ sub s x ⟧ₑ ρ ≡ ⟦ x ⟧ₑ (sub-env s ρ)
⟦⟧ₑ-sub (var x) s ρ = lookup-comm s ρ x
⟦⟧ₑ-sub (zero) s ρ = refl
⟦⟧ₑ-sub (suc x) s ρ = cong suc (⟦⟧ₑ-sub x s ρ)
⟦⟧ₑ-sub (plus x y) s ρ = cong₂ _+_ (⟦⟧ₑ-sub x s ρ) (⟦⟧ₑ-sub y s ρ)

sub-eq : (ρ : Env (E m) n) → InterpEq x y → InterpEq (sub ρ x) (sub ρ y)
sub-eq {x = x}{y} s p ρ = ⟦⟧ₑ-sub x s ρ ⊡ p (sub-env s ρ) ⊡ (sym (⟦⟧ₑ-sub y s ρ))

-- Symbolic axioms
data Ax : (n : ℕ) → (a b : E n) → Set where
  lid : Ax 1 (plus (var zero) (zero)) (var zero)
  -- ... more stuff
  --apply : ∀ {x y} → (ρ : Env (E n) m) → Ax m x y → Ax n (sub ρ x) (sub ρ y)

-- Proofs of (in)equalities.  Equivalence relation with axioms and the
-- way to apply axioms to arbitrary expressions.
data Eq (n : ℕ) : E n → E n → Set where
  `refl : Eq n x x
  `sym : Eq n x y → Eq n y x
  `trans : Eq n x y → Eq n y z → Eq n x z
  `axiom : Ax n x y → Eq n x y
  `apply : Eq n x y → (ρ : Env (E n) n) → Eq n (sub ρ x) (sub ρ y)

-- Interpretation of axioms as equalities.
⟦_⟧ₐ : Ax n x y → InterpEq x y
⟦ lid ⟧ₐ ρ = +-identityʳ _

-- Interpretation of Eq into equalities of interpretations.
-- TODO: probably we want cong as well.
⟦_⟧ : Eq n x y → (∀ {x y} → Ax n x y → InterpEq x y) → InterpEq x y
⟦ `refl ⟧ α ρ = refl
⟦ `sym eq ⟧ α ρ = sym (⟦ eq ⟧ α ρ)
⟦ `trans eq eq₁ ⟧ α ρ = trans (⟦ eq ⟧ α ρ) (⟦ eq₁ ⟧ α ρ)
⟦ `axiom x ⟧ α ρ = α x ρ
⟦ `apply {x = x}{y} e s ⟧ α ρ = ⟦⟧ₑ-sub x s ρ ⊡ ⟦ e ⟧ α (sub-env s ρ) ⊡ sym (⟦⟧ₑ-sub y s ρ)


-- Example
ex : Eq 1 (plus (plus (var zero) (zero)) (zero)) (var zero)
ex = `trans (`apply (`axiom lid) (ε ▹ plus (var zero) zero)) (`axiom lid)

ex-interp = ⟦ ex ⟧ ⟦_⟧ₐ




-- Translation with double negation
InterpNeq : E n → E n → Set
InterpNeq {n} a b = (ρ : Env ℕ n) → ¬ (⟦ a ⟧ₑ ρ ≢ ⟦ b ⟧ₑ ρ)

-- TODO ¬¬ is a monad
cong¬ : (Y → X) → ¬ X → ¬ Y
cong¬ f ¬x y = ¬x (f y)

cong¬¬ : (X → Y) → ¬ ¬ X → ¬ ¬ Y
cong¬¬ f ¬¬x ¬y = ¬¬x (cong¬ f ¬y)

app¬¬ : ¬ ¬ (X → Y) → ¬ ¬ X → ¬ ¬ Y 
app¬¬ ¬¬f ¬¬x ¬y = ¬¬x λ x → ¬¬f λ f → ¬y (f x)

return¬¬ : X → ¬ ¬ X
return¬¬ x ¬x = ¬x x

⟦_⟧' : Eq n x y → (∀ {x y} → Ax n x y → InterpEq x y) → InterpNeq x y
⟦ `refl ⟧' α ρ z = z refl
⟦ `sym e ⟧' α ρ = cong¬¬ sym (⟦ e ⟧' α ρ)
⟦ `trans e e₁ ⟧' α ρ = let t = ⟦ e ⟧' α ρ; u = ⟦ e₁ ⟧' α ρ in app¬¬ (cong¬¬ trans t) u 
⟦ `axiom x ⟧' α ρ = return¬¬ (α x ρ)
⟦ `apply {x = x}{y} e s ⟧' α ρ = let t =  ⟦ e ⟧' α (sub-env s ρ) in app¬¬ (cong¬¬ trans (return¬¬ (⟦⟧ₑ-sub x s ρ))) (app¬¬ (cong¬¬ trans t) (return¬¬ (sym (⟦⟧ₑ-sub y s ρ))))

neg : {a b : ℕ} → ¬ (a ≢ b) → a ≡ b
neg {a} {b} ¬¬p with a ≟ b
... | yes p = p
... | no ¬p = ⊥-elim (¬¬p ¬p)

ex-interp' = neg ∘ ⟦ ex ⟧' ⟦_⟧ₐ




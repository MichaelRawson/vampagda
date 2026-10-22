import Relation.Binary.Reasoning.Setoid as EqReasoning
open import Relation.Binary

record G : Set₁ where
  infixl 10 _⊡_
  infixl 5  _~_
  field
    X : Set
    _~_ : X → X → Set
    `refl : ∀ {x} → x ~ x
    `sym : ∀ {x y} → x ~ y → y ~ x
    `trans : ∀ {x y z} → x ~ y → y ~ z → x ~ z
    `cong : ∀ {x y} → (f : X → X) → x ~ y → f x ~ f y

    _⊡_ : X → X → X
    ε : X

    assoc : ∀ x y z → (x ⊡ y) ⊡ z ~ x ⊡ (y ⊡ z) 
    idl : ∀ x → ε ⊡ x ~ x
    sq : ∀ x → x ⊡ x ~ ε

  ~-isEquiv : IsEquivalence _~_
  ~-isEquiv = record { refl = `refl ; sym = `sym ; trans = `trans }

  ~-Setoid : Setoid _ _
  ~-Setoid = record { isEquivalence = ~-isEquiv }

  module ~-Reasoning = EqReasoning ~-Setoid

module _ (g : G) where
  open G g
  open ~-Reasoning

  idr : ∀ x → x ⊡ ε ~ x
  idr x 
    = begin
        x ⊡ ε                         ≈⟨ `cong (x ⊡_) (`sym (sq x)) ⟩
        x ⊡ (x ⊡ x)                   ≈⟨ `sym (assoc x x x) ⟩
        (x ⊡ x) ⊡ x                   ≈⟨ `cong (_⊡ x) (sq x) ⟩
        ε ⊡ x                         ≈⟨ idl x ⟩
        x
      ∎

  comm : ∀ x y → x ⊡ y ~ y ⊡ x
  comm x y 
    = begin
        x ⊡ y                         ≈⟨ `sym (idl (x ⊡ y)) ⟩
        ε ⊡ (x ⊡ y)                   ≈⟨ `cong (_⊡ _) (`sym (sq (y ⊡ x))) ⟩
        ((y ⊡ x) ⊡ (y ⊡ x)) ⊡ (x ⊡ y) ≈⟨ assoc (y ⊡ x) (y ⊡ x) (x ⊡ y) ⟩
        (y ⊡ x) ⊡ ((y ⊡ x) ⊡ (x ⊡ y)) ≈⟨ `cong ((y ⊡ x) ⊡_) (assoc y x (x ⊡ y)) ⟩
        (y ⊡ x) ⊡ (y ⊡ (x ⊡ (x ⊡ y))) ≈⟨ `cong (λ u → (y ⊡ x) ⊡ (y ⊡ u)) (`sym (assoc x x y)) ⟩
        (y ⊡ x) ⊡ (y ⊡ ((x ⊡ x) ⊡ y)) ≈⟨ `cong (λ u → (y ⊡ x) ⊡ (y ⊡ (u ⊡ y))) (sq x) ⟩
        (y ⊡ x) ⊡ (y ⊡ (ε ⊡ y))       ≈⟨ `cong (λ u → (y ⊡ x) ⊡ (y ⊡ u)) (idl y) ⟩
        (y ⊡ x) ⊡ (y ⊡ y)             ≈⟨ `cong (_ ⊡_) (sq y) ⟩
        (y ⊡ x) ⊡ ε                   ≈⟨ idr (y ⊡ x) ⟩
        y ⊡ x
      ∎




open import Data.List
open import Data.String using (String)
open import Text.Printf
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Extract
open import Smt

infixl 10 _⊡_
_⊡_ = trans

{-# DISPLAY trans = _⊡_ #-}

rw : ∀ {A : Set} {l r : A} → l ≡ r → ∀ (C : A → Set) → C l → C r
rw refl _ cl = cl

record MaybeSym (A B : Set) : Set where
  field
    maybe_sym : A → B
open MaybeSym {{...}} public

instance
  YesSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (r ≡ l)
  YesSym = record {maybe_sym = sym}

  NoSym : {A : Set} → {l r : A} → MaybeSym (l ≡ r) (l ≡ r)
  NoSym = record {maybe_sym = λ x → x}

module TestLiterals where
  open import Data.Nat
  foo : ℕ → ℕ
  foo x = x + 5

  postulate
    foo-goal : ∀ x → foo x ≡ 5 + x

  ex : String
  ex = print-prog ([ kdata ℕ ]
                   ++ kfun _+_ 
                   ++ kfun foo
                   ++ [ kgoal foo-goal ])

module TestNatProperties where
  open import Data.Nat
  
  postulate
    -- This is a list of that Vampire can prove
    -- in succession.  I.e. every next theorem requires
    -- the previous ones to be passed as an assumption.
    +-suc : ∀ a b → a + suc b ≡ suc (a + b)
    +-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
    +-comm : ∀ a b → a + b ≡ b + a
    *-suc : ∀ a b → a * suc b ≡ a + (a * b)

    *-assoc : ∀ a b c → a * (b * c) ≡ a * (b * c)
    *-comm : ∀ a b → a * b ≡ b * a

  ex : String
  ex = print-prog ([ kdata ℕ ]
                   ++ kfun _+_ 
                   ++ kfun _*_ 
                   ++ [ kthm +-suc ]
                   ++ [ kthm +-assoc ]
                   ++ [ kthm +-comm ]
                   ++ [ kthm *-suc ]
                   ++ [ kthm *-assoc ]
                   ++ [ kgoal *-comm ]
                  )
  -- This looks very promising

module TestNatDiv where
  open import Data.Nat
  open import Data.Nat.DivMod
  -- This is the file where all the proofs about
  -- division are defined manually.
  --open import Data.Nat.DivMod.Core
  open import Agda.Builtin.Nat 
   renaming (div-helper to divₕ; mod-helper to modₕ)

  postulate
    -- Works
    a[modₕ]1≡0 : ∀ a → modₕ 0 0 a 0 ≡ 0

    -- Works if first is a lemma
    modₕ-skipTo0 : ∀ acc n a b → modₕ acc n (b + a) a ≡ modₕ (a + acc) n b 0
    n[modₕ]n≡0 : ∀ acc v → modₕ acc (acc + v) (suc v) v ≡ 0
 
 
    -- This one doesn't work
    +-suc : ∀ a b → a + suc b ≡ suc (a + b)
    +-idr : ∀ a → a + 0 ≡ a
    a≤n⇒a[modₕ]n≡a : ∀ acc n a b → modₕ acc n a (a + b) ≡ acc + a

  ex : String
  ex = print-prog ([ kdata ℕ ]
                   ++ kfun _+_ 
                   ++ kfun _*_
                   ++ kfun modₕ
                   ++ [ kthm +-suc ]
                   ++ [ kthm +-idr ]
                   ++ [ kgoal a≤n⇒a[modₕ]n≡a ])


module Group where
  postulate
    X : Set
    mul : X → X → X
    eps : X

    assoc : ∀ x y z → mul (mul x y) z ≡ mul x (mul y z) 
    idl : ∀ x → mul eps x ≡ x
    sq : ∀ x → mul x x ≡ eps

    comm : ∀ x y → mul x y ≡ mul y x

  ex : String
  ex = print-prog ([ kfun-ty mul ]
                   ++ [ kfun-ty eps ]
                   ++ [ kthm  assoc ]
                   ++ [ kthm  idl ]
                   ++ [ kthm  sq ]
                   ++ [ kgoal comm ])


module Reals where
  open import Data.Nat using (zero; suc; ℕ)
  import Algebra.Structures as AlgebraStructures
  import Algebra.Definitions as AlgebraDefinitions

  postulate
    ℝ : Set

  open AlgebraStructures  {A = ℝ} _≡_
  open AlgebraDefinitions {A = ℝ} _≡_

  postulate
    π     : ℝ
    _+_   : ℝ → ℝ → ℝ
    _*_   : ℝ → ℝ → ℝ
    fromℕ : ℕ → ℝ
    -_    : ℝ → ℝ

  infixl 6 _-_
  infixl 6 _+_
  infixl 10 _*_
  infixl 15 -_

  _-_ : ℝ → ℝ → ℝ
  a - b = a + (- b)
  𝟘 = fromℕ 0
  𝟙 = fromℕ 1

  postulate
    -- We can use standard definitions, which is good!
    --comm-ring : IsCommutativeRing _+_ _*_ -_ 𝟘 𝟙
    
    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity 𝟘 _+_
    +-inv : LeftInverse 𝟘 -_ _+_

    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

    *-+-dist : _*_ DistributesOverˡ _+_



    -- We have to decide how do we pass these things.
    --inv : (x : ℝ) → x ≢ 𝟘 → ℝ 

    inv : (x : ℕ) → ℝ -- 1 / (1 + x)
    inv-mul : ∀ x → inv x * fromℕ (suc x) ≡ 𝟙

    sin : ℝ → ℝ
    cos : ℝ → ℝ

  data ℂ : Set where
    _+_i : ℝ → ℝ → ℂ

  _+ᶜ_ : ℂ → ℂ → ℂ
  (a + b i) +ᶜ (c + d i) = (a + c) + (b + d) i
  
  _*ᶜ_ : ℂ → ℂ → ℂ
  (a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d - b * c) i
 
  --+ᶜ-asoc : Associative _+ᶜ_


  import Agda.Builtin.Nat

  -- 0*x = (x + -x)*x = x*x + (-x)*x
  -- (x + -x = 0) xy + -x(y) = 0 => xy = -x(y)
  -- x + -x = 0

  -- Goal
  postulate
    test : ∀ x → x * 𝟙 ≡ x
  open IsCommutativeRing comm-ring public

  ex : String
  ex = print-prog ([ kdata ℕ ]
                   --++ [ kfun-ty _+_ ] 
                   ++ [ kfun-ty _*_ ]
                   ++ [ kfun-ty fromℕ ] 
                   ++ [ kthm *-comm ]
                   ++ [ kthm *-comm ]
                   ++ [ kthm *-identityˡ ]
                   ++ [ kgoal test ])

  -- Stupid bug, see https://github.com/agda/agda/issues/8034
  WTF??? : getname *-identityˡ ≡ getname +-identityˡ
  WTF??? = _≡_.refl

open import Data.Nat
open import Data.List
open import Data.String using (String)
open import Relation.Binary.PropositionalEquality hiding ([_])

open import Extract
open import Smt

infixl 10 _⊡_
_⊡_ = trans

module TestLiterals where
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



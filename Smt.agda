open import Data.List as L
open import Data.String as S
open import Data.Product
open import Text.Printf
open import Function using (_$_; _∘_)
open import Data.Nat

Id = String
--Ty = String


-- Well... Maybe a bit more structure than this?
data Exp : Set where
  var const : Id → Exp
  call : Id → List Exp → Exp

Ty = Exp
Binder = Id × Ty
Arg = Id × List Binder
  
data Smt : Set where
  dec-const : (name : Id) → Ty → Smt
  dec-sort : (name : Id) (level : ℕ) → Smt
  dec-type : (name : Id) (constructors : List Arg) → Smt
  dec-fun : (name : Id) (args : List Ty) → Ty → Smt
  assert : (name : Id)(vars : List Binder) (body : Exp) → Smt
  assert-not : (name : Id)(vars : List Binder) (imps : List Binder)
               (body : Exp) → Smt

Prog = List Smt

print-exp : Exp → String
print-ty = print-exp

print-smts : List Smt → String

print-binders : List Binder → String
print-binders = S.intersperse " " ∘ L.map (λ (n , ty) → printf "(%s %s)" n (print-ty ty))

-- Turn binders into constant declaraions
-- binders-const : List Binder → String
-- binders-const = S.intersperse "\n" ∘ L.map (λ (n , ty) → printf "(declare-const %s %s)" n (print-ty ty))

print-arg : Arg → String
print-arg (n , bs) = printf "(%s %s)" n (print-binders bs)

print-args : List Arg → String
print-args = S.intersperse " " ∘ L.map print-arg

print-exps : List Exp → String
print-exps [] = ""
print-exps (x ∷ []) = print-exp x
print-exps (x ∷ xs) = printf "%s %s" (print-exp x) (print-exps xs)

print-exp (var x) = x
print-exp (const x) = x
print-exp (call x es) = printf "(%s %s)" x (print-exps es)

{-# TERMINATING #-} -- This is fine, we just need to inline maps.
print-smt : Smt → String
print-smt (dec-const name ty)
  = printf "(declare-const %s %s)" name (print-exp ty)
print-smt (dec-sort name lvl)
  = printf "(declare-sort %s %u)" name lvl
print-smt (dec-type name constructors) 
  = printf "(declare-datatype %s (%s))" name (print-args constructors)
print-smt (dec-fun name args ty)
  = printf "(declare-fun %s (%s) %s)" name (S.intersperse " " $ L.map (print-ty) args)  (print-ty ty)
print-smt (assert name vars body) 
  = printf "(assert (! (forall (%s) %s) :named %s))" (print-binders vars) (print-exp body) name
print-smt (assert-not name vars imps body) 
  = printf "%s\n%s\n(assert-not (! %s :named %s))" 
          --(binders-const vars)
          (print-smts $ L.map (λ (n , ty) → dec-const n ty) vars)
          (print-smts $ L.map (λ (n , e) → assert n [] e) imps)
          (print-exp body) name


print-smts = S.intersperse "\n" ∘ L.map print-smt
print-prog = print-smts

private module Test where
  open import Relation.Binary.PropositionalEquality hiding ([_])

  pattern arg₀ x = x , []
  pattern eq a b = call "=" (a ∷ b ∷ [])
  pattern plus a b = call "plus" (a ∷ b ∷ [])
  pattern s x = call "s" (x ∷ [])

  _ : print-smt (assert "blah"  (("x" , const "nat") ∷ ("y" , const "nat")  ∷ [])
                        (eq (var "x") (var "x"))) 
      ≡ "(assert (! (forall ((x nat) (y nat)) (= x x)) :named blah))"
  _ = refl

  ex : Prog
  ex = 
    -- datatype
    dec-type "nat" (arg₀ "zero" ∷ ("s" , [ "p" , const "nat" ]) ∷ [])

    -- function
    ∷ dec-fun "plus" (const "nat" ∷ const "nat" ∷ []) (const "nat") 

    -- equations
    ∷ assert "plus-z"
             (("x" , const "nat") ∷ []) 
             (eq (plus (const "zero") (var "x"))
                 (var "x"))
    ∷ assert "plus-s"
             (("x" , const "nat") ∷ ("y" , const "nat") ∷ []) 
             (eq (plus (s (var "x")) (var "y")) 
                 (s (plus (var "x") (var "y"))))

    -- our theorem
    ∷ assert-not "+-suc"
                 (("x" , const "nat") ∷ ("y" , const "nat") ∷ [])
                 []
                 (eq (plus (var "x") (s (var "y")))
                     (s (plus (var "x") (var "y"))))
    ∷ []



  expp : String
  expp = print-prog ex

  {-

  ; inductive definition of natural numbers
  (declare-datatype nat ((zero) (s (p nat))))

  ; plus is a free function defined by cases
  (declare-fun plus (nat nat) nat)
  (assert (forall ((x nat)) (= (plus zero x) x)))
  (assert (forall ((x nat) (y nat)) (= (plus (s x) y) (s (plus x y)))))

  ; goal
  (assert-not (forall ((x nat) (y nat)) (= (plus x (s y)) (s (plus x y)))))

  -}

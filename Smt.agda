open import Data.List as L
open import Data.String as S
open import Data.Product
open import Text.Printf
open import Function using (_$_; _∘_)
open import Data.Nat

Id = String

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
  -- datatypes declared together, so that they may refer to each other
  dec-types : List (Id × List Arg) → Smt
  dec-fun : (name : Id) (args : List Ty) → Ty → Smt
  assert : (name : Id)(vars : List Binder) (body : Exp) → Smt
  assert-not : (name : Id)(vars : List Binder) (imps : List Binder)
               (body : Exp) → Smt

Prog = List Smt

print-exps : List Exp → String

print-exp : Exp → String
print-exp (var x) = x
print-exp (const x) = x
print-exp (call x []) = x
print-exp (call x es) = printf "(%s %s)" x (print-exps es)

print-exps [] = ""
print-exps (x ∷ []) = print-exp x
print-exps (x ∷ xs) = printf "%s %s" (print-exp x) (print-exps xs)

print-ty = print-exp

print-binders : List Binder → String
print-binders = S.intersperse " " ∘ L.map (λ (n , ty) → printf "(%s %s)" n (print-ty ty))

print-arg : Arg → String
print-arg (n , []) = printf "(%s)" n
print-arg (n , bs) = printf "(%s %s)" n (print-binders bs)

print-args : List Arg → String
print-args = S.intersperse " " ∘ L.map print-arg

print-dec-const : Id → Ty → String
print-dec-const name ty = printf "(declare-const %s %s)" name (print-ty ty)

print-assert : Id → List Binder → Exp → String
print-assert name [] body
  = printf "(assert (! %s :named %s))" (print-exp body) name
print-assert name vars body
  = printf "(assert (! (forall (%s) %s) :named %s))" (print-binders vars) (print-exp body) name

print-smt : Smt → String
print-smt (dec-const name ty)
  = print-dec-const name ty
print-smt (dec-sort name lvl)
  = printf "(declare-sort %s %u)" name lvl
print-smt (dec-type name constructors)
  = printf "(declare-datatype %s (%s))" name (print-args constructors)
print-smt (dec-types ds)
  = printf "(declare-datatypes (%s) (%s))"
      (S.intersperse " " $ L.map (λ (n , _) → printf "(%s 0)" n) ds)
      (S.intersperse " " $ L.map (λ (_ , cs) → printf "(%s)" (print-args cs)) ds)
print-smt (dec-fun name args ty)
  = printf "(declare-fun %s (%s) %s)" name (S.intersperse " " $ L.map (print-ty) args)  (print-ty ty)
print-smt (assert name vars body)
  = print-assert name vars body
print-smt (assert-not name vars imps body)
  = S.intersperse "\n" $ L.map (λ (n , ty) → print-dec-const n ty) vars
                      L.++ L.map (λ (n , e) → print-assert n [] e) imps
                      L.++ [ printf "(assert-not (! %s :named %s))" (print-exp body) name ]

print-smts : List Smt → String
print-smts = S.intersperse "\n" ∘ L.map print-smt

print-prog = print-smts

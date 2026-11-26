-- Tests of Smt: printing commands, and a small program.
module SmtTests where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.List using (List; []; _∷_; [_])
open import Data.Product using (_,_)
open import Smt

pattern arg₀ x = x , []
pattern eq a b = call "=" (a ∷ b ∷ [])
pattern plus a b = call "plus" (a ∷ b ∷ [])
pattern s x = call "s" (x ∷ [])

_ : print-smt (assert "blah"  (("x" , const "nat") ∷ ("y" , const "nat")  ∷ [])
                      (eq (var "x") (var "x")))
    ≡ "(assert (! (forall ((x nat) (y nat)) (= x x)) :named blah))"
_ = refl

-- Nullary applications and constructors, no empty forall
_ : print-smts (dec-type "nat" (arg₀ "zero" ∷ ("s" , [ "p" , const "nat" ]) ∷ [])
                ∷ assert "z" [] (eq (call "zero" []) (call "zero" []))
                ∷ [])
    ≡ "(declare-datatype nat ((zero) (s (p nat))))\n(assert (! (= zero zero) :named z))"
_ = refl

-- a small program: ℕ as a datatype, plus defined by cases, and the goal
-- x + suc y ≡ suc (x + y)
ex : Prog
ex = dec-type "nat" (arg₀ "zero" ∷ ("s" , [ "p" , const "nat" ]) ∷ [])
   ∷ dec-fun "plus" (const "nat" ∷ const "nat" ∷ []) (const "nat")
   ∷ assert "plus-z" (("x" , const "nat") ∷ [])
            (eq (plus (const "zero") (var "x")) (var "x"))
   ∷ assert "plus-s" (("x" , const "nat") ∷ ("y" , const "nat") ∷ [])
            (eq (plus (s (var "x")) (var "y")) (s (plus (var "x") (var "y"))))
   ∷ assert-not "+-suc" (("x" , const "nat") ∷ ("y" , const "nat") ∷ []) []
                (eq (plus (var "x") (s (var "y"))) (s (plus (var "x") (var "y"))))
   ∷ []

_ : print-prog ex
    ≡ "(declare-datatype nat ((zero) (s (p nat))))\n\
      \(declare-fun plus (nat nat) nat)\n\
      \(assert (! (forall ((x nat)) (= (plus zero x) x)) :named plus-z))\n\
      \(assert (! (forall ((x nat) (y nat)) (= (plus (s x) y) (s (plus x y)))) :named plus-s))\n\
      \(declare-const x nat)\n\
      \(declare-const y nat)\n\
      \(assert-not (! (= (plus x (s y)) (s (plus x y))) :named +-suc))"
_ = refl

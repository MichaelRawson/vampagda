{-# OPTIONS --allow-exec #-}
-- Prove a goal with Vampire from inside Agda:
--
--   lemma : ∀ u v → u + v ≡ v → u ≡ ze
--   lemma = by-vampire (neutl ∷ negl ∷ assoc ∷ [])
--
-- The problem (see Problem) goes to Vampire, its proof to isinglass, and
-- isinglass's Agda proof to tools/ising-term.py, which prints the body
-- of the proof: an expression over the opaque names of the problem.  The
-- macro checks the type of the proofs, checks the body in the context of
-- its binders, declares the proof and fills the hole as apply-proof does.
--
-- Setup: the programs of the Config listed in the executables file of
-- Agda (see tools/executables), and {-# OPTIONS --allow-exec #-} where
-- the macro is used.  isinglass's proofs use _≡_, sym, trans and cong,
-- so they must be in scope there.
module Vampire where

open import Reflection hiding (_>>=_; pure; _>>_)
open import Reflection.TCM.Instances
open import Agda.Builtin.Reflection using (checkFromStringTC)
open import Agda.Builtin.Reflection.External using (execTC)

open import Data.List as L using (List; []; _∷_; [_])
open import Data.String as S using (String)
open import Data.String.Properties using (_==_)
open import Data.Product using (_,_)
open import Data.Nat using (_≡ᵇ_)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (Bool; true; false; if_then_else_; not)
open import Data.Bool.ListAction using (any)

open import Effect.Monad
open RawMonad {{...}}

open import Smt using (print-prog)
import Problem as P
open P using (Hints; hole-problem; proof-type; fill)
open P public using (Hints; []; _∷_; vampire-problem; apply-proof)
-- the constructors of List too, for the fields of Config; Agda tells
-- them from those of Hints by the expected type
open import Data.List public using ([]; _∷_)

-- The programs are given by their names in the executables file; where
-- they are is up to that file.
record Config : Set where
  field
    vampire : String
    vampire-args : List String      -- besides the input and proof format
    isinglass : String
    optimise : Bool                 -- let isinglass simplify its proofs
    converter : String              -- isinglass's module to an expression

default-config : Config
default-config = record
  { vampire = "vampire"
  ; vampire-args = "-t" ∷ "5" ∷ []
  ; isinglass = "ising"
  ; optimise = true
  ; converter = "ising-term.py"
  }

-- run a program, fail if its exit code is not 0
run : String → List String → String → TC String
run exe args input = do
  (code , out , err) ← execTC exe args input
  if code ≡ᵇ 0 then return out
    else typeError (strErr (exe S.++ " failed:\n") ∷ strErr err ∷ strErr out ∷ [])

-- whether Vampire found a proof, by its SZS status
unsatisfiable : String → Bool
unsatisfiable out = any (λ l → S.unwords (L.take 4 (S.words l)) == "% SZS status Unsatisfiable")
                        (S.lines out)

-- the proof without the comments around it
proof-lines : String → String
proof-lines out = S.unlines (L.filterᵇ (λ l → not (comment (S.toList l))) (S.lines out))
  where
    comment : List _ → Bool
    comment ('%' ∷ _) = true
    comment _ = false

-- check with k in the context of the binders of a Π type, then close
-- the result with λs
under : Type → (Type → TC Term) → TC Term
under (pi a (abs x b)) k = (λ t → lam visible (abs x t)) <$> extendContext x a (under b k)
under t k = k t

-- the body of a proof of the problem
prove : Config → String → TC String
prove cfg problem = do
  -- the exit code is not 0 on a time limit, 0 on other failures
  (_ , out , err) ← execTC vampire ("--input_syntax" ∷ "smtlib2" ∷ "-p" ∷ "tptp" ∷ vampire-args) problem
  if unsatisfiable out then return tt
    else typeError (strErr "Vampire found no proof:\n" ∷ strErr err ∷ strErr out ∷ [])
  let flags = if optimise then [ "--optimise" ] else []
  ising ← run isinglass (flags L.++ "vampire" ∷ "agda" ∷ []) (proof-lines out)
  run converter [] ising
  where open Config cfg

-- prove the goal of a hole, declare the proof and fill the hole with it
run-vampire : Config → Hints → Term → TC ⊤
run-vampire cfg hints hole = do
  p ← hole-problem hints hole
  body ← prove cfg (print-prog (P.Problem.smt p))
  f ← freshName "vampire-proof"
  inContext [] (do
    ty ← checkFromStringTC (proof-type p) (agda-sort (Sort.lit 1))
    pf ← under ty (checkFromStringTC body)
    declareDef (vArg f) ty
    defineFun f [ Clause.clause [] [] pf ])
  fill p (def f []) hole

macro
  -- e.g.  by-vampire-with (record default-config { vampire-args = "-t" ∷ "60" ∷ [] }) hints
  by-vampire-with : Config → Hints → Term → TC ⊤
  by-vampire-with = run-vampire

  by-vampire : Hints → Term → TC ⊤
  by-vampire = run-vampire default-config

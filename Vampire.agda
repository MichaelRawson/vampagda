{-# OPTIONS --allow-exec #-}
-- Prove a goal with Vampire from inside Agda:
--
--   lemma : ∀ u v → u + v ≡ v → u ≡ ze
--   lemma = by-vampire (neutl ∷ negl ∷ assoc ∷ [])
--
-- The problem (see Problem) goes to Vampire, and its proof to isinglass,
-- whose agda back end prints the body of the proof: an expression over the
-- opaque names of the problem.  The macro checks the type of the proofs,
-- checks the proof (the body under λs for those names), declares it and
-- fills the hole as apply-proof does.
--
-- To keep a proof instead of finding it again at every check,
--
--   lemma = print-vampire-proof "ze-uniq" (neutl ∷ negl ∷ assoc ∷ [])
--
-- writes it to a module of its own, and fails
-- with the text to replace the call by: the proof applied to the terms of
-- the problem, with a local import of that module.  Then the lemma needs
-- neither the provers nor --allow-exec.  apply-vampire-proof does the
-- same, but the text applies the proof by apply-proof, which finds the
-- terms itself (by reflection, at every check), for when Agda cannot read
-- back the printed terms.
--
-- Setup: the programs of the Config listed in the executables file of
-- Agda (see tools/executables), and {-# OPTIONS --allow-exec #-} where
-- the macro is used.  isinglass's proofs use _≡_, sym, trans and cong,
-- so they must be in scope there, and letp, which Vampire exports.
module Vampire where

open import Reflection hiding (_>>=_; pure; _>>_)
open import Reflection.TCM.Instances
open import Agda.Builtin.Reflection using (checkFromStringTC; formatErrorParts)
open import Agda.Builtin.Reflection.External using (execTC)

open import Data.List as L using (List; []; _∷_; [_])
open import Data.String as S using (String)
open import Data.String.Properties using (_==_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Nat using (_≡ᵇ_)
open import Agda.Builtin.Char using (primCharEquality)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (Bool; true; false; if_then_else_; not)
open import Data.Bool.ListAction using (any)

open import Effect.Monad
open RawMonad {{...}}

open import Smt using (print-prog)
import Problem as P
open P using (Hints; hole-problem; proof-type; proof-binders; fill; sorted; premise)
open P public using (Hints; []; _∷_; vampire-problem; apply-proof; letp; ⊥; ⊥-elim)
-- the constructors of List too, for the fields of Config; Agda tells
-- them from those of Hints by the expected type
open import Data.List public using ([]; _∷_)

-- Further type arguments that isinglass can give, which Agda would
-- otherwise solve by metas (isinglass --implicits).  isinglass always
-- gives the sorts of trans, sym and cong; these made no difference.
data Implicit : Set where
  eq-sort : Implicit                -- the sort of _≡_ in types (eq)
  letp-result : Implicit            -- the result of letp (letp)

implicit-kind : Implicit → String
implicit-kind eq-sort = "eq"
implicit-kind letp-result = "letp"

-- The programs are given by their names in the executables file; where
-- they are is up to that file.  print-vampire-proof writes the module
-- <proofs-module>.<the current module>.<name> under proofs-root, a
-- directory relative to where Agda runs, which must be on the include path
-- (Agda does not tell a macro where the file being checked is).
record Config : Set where
  field
    vampire : String
    vampire-args : List String      -- besides the input and proof format
    isinglass : String
    optimise : Bool                 -- let isinglass simplify its proofs
    implicits : List Implicit       -- further type arguments isinglass gives
    proofs-root : String
    proofs-module : String

default-config : Config
default-config = record
  { vampire = "vampire"
  ; vampire-args = "-t" ∷ "5" ∷ []
  ; isinglass = "ising"
  ; optimise = true
  ; implicits = []
  ; proofs-root = "."
  ; proofs-module = "VampireProofs"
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

-- the body of a proof of the problem, by an isinglass back end; complete:
-- isinglass fails rather than leave holes for steps it cannot translate
prove : Config → Bool → String → String → TC String
prove cfg complete backend problem = do
  -- the exit code is not 0 on a time limit, 0 on other failures
  (_ , out , verr) ← execTC vampire ("--input_syntax" ∷ "smtlib2" ∷ "-p" ∷ "tptp" ∷ vampire-args) problem
  let flags = (if optimise then [ "--optimise" ] else [])
              L.++ (if L.null implicits then []
                    else [ "--implicits=" S.++ S.intersperse "," (L.map implicit-kind implicits) ])
  -- Vampire's output goes to isinglass as it is (its comments are
  -- Prolog's), and is read here only if isinglass fails, to tell why:
  -- splitting it into lines took Agda longer than the provers
  (code , pf , err) ← execTC isinglass (flags L.++ (if complete then [ "--complete" ] else [])
                                        L.++ "vampire" ∷ backend ∷ []) out
  if code ≡ᵇ 0 then return pf
    else if unsatisfiable out
      then typeError (strErr (if complete then holes else isinglass S.++ " failed:\n") ∷ strErr err ∷ strErr pf ∷ [])
      else typeError (strErr "Vampire found no proof:\n" ∷ strErr verr ∷ strErr out ∷ [])
  where
    open Config cfg
    holes = S.concat
      ( "isinglass cannot translate every step of Vampire's proof, so the\n"
      ∷ "proof would have holes.  print-vampire-proof with the same hints\n"
      ∷ "writes it with its holes to a module, for you to fill by hand.\n"
      ∷ "isinglass said:\n" ∷ [])

-- Agda's error for a proof that does not check is lost (catchTC drops
-- it), and would point into the proof text anyway; the manual path shows
-- it in place
rejected : ∀ {A : Set} → String → TC A
rejected body = typeError (L.map strErr
  ( "Agda does not accept isinglass's proof of this goal.  To see why, prove\n"
  ∷ "it by hand: replace by-vampire by vampire-problem with the same hints,\n"
  ∷ "and follow its steps with this proof as the output of step 2:\n\n"
  ∷ body ∷ []))

-- prove the goal of a hole, declare the proof and fill the hole with it;
-- isinglass fails rather than leave holes for steps it cannot translate
-- (complete), which a declared proof could not have.  The proof is checked
-- as one closed λ: checking its body in a context extended by its binders
-- (extendContext) took far more memory and time (for a proof of 36 KB,
-- 3.4 GB more and 10 s rather than 0.1 GB and 1 s)
run-vampire : Config → Hints → Term → TC ⊤
run-vampire cfg hints hole = do
  p ← hole-problem hints hole
  body ← prove cfg true "agda" (print-prog (P.Problem.smt p))
  f ← freshName "vampire-proof"
  let bs = L.map proj₁ (proof-binders p)
  let closed = if L.null bs then body else "λ " S.++ S.unwords bs S.++ " →\n" S.++ body
  inContext [] (do
    ty ← checkFromStringTC (proof-type p) (agda-sort (Sort.lit 1))
    pf ← catchTC (checkFromStringTC closed ty) (rejected closed)
    declareDef (vArg f) ty
    defineFun f [ Clause.clause [] [] pf ])
  fill p (def f []) hole

------------------------------------------------------------------------
-- Proofs kept in modules of their own

-- the module that the macro is used in, from a fresh name M._.n or M.n
current-module : TC (List String)
current-module = do
  n ← freshName "here"
  return (L.filterᵇ (λ x → not (x == "_")) (but-last (S.wordsByᵇ (λ c → primCharEquality c '.') (showName n))))
  where
    but-last : List String → List String
    but-last [] = []
    but-last (_ ∷ []) = []
    but-last (x ∷ xs) = x ∷ but-last xs

-- a name that can be the last part of a module name
module-part : String → Bool
module-part s = not (L.null (S.toList s)) Data.Bool.∧ not (any forbidden (S.toList s))
  where
    forbidden : _ → Bool
    forbidden c = any (primCharEquality c) (S.toList " \t\n.;{}()@\"")

-- a term as text: Agda prints it for error messages, and marks a
-- projection by a dot (.Grp.V G), which is not Agda's syntax, so the dots
-- are dropped (Grp.V G)
printed : Term → TC String
printed k = do
  s ← formatErrorParts [ termErr k ]
  let t = S.fromList (undotted true (S.toList s))
  return (if any (primCharEquality ' ') (S.toList t) then "(" S.++ t S.++ ")" else t)
  where
    -- a dot at the start of a word goes (start: at the start of one)
    undotted : Bool → List _ → List _
    undotted true ('.' ∷ cs) = undotted false cs
    undotted _ (c ∷ cs) = c ∷ undotted (primCharEquality c ' ' Data.Bool.∨ primCharEquality c '(') cs
    undotted _ [] = []

-- the binders of the goal of p, and the arguments of its proof after the
-- terms of its symbols and hints: the goal's variables, then its premises
goal-binders : P.Problem → List String × List String
goal-binders p = let bs = P.Problem.goal p in
  L.map proj₁ bs , L.map proj₁ (P.of-kind sorted bs L.++ P.of-kind premise bs)

-- the proof module: the proof of the problem, with the letp of its body
-- defined there, so that the module needs nothing of this repository
proof-module : String → P.Problem → String → String
proof-module m p body = let bs = proof-binders p in S.concat
  ( "module " ∷ m ∷ " where\n\n"
  ∷ "-- written by print-vampire-proof: Vampire's proof, translated by isinglass\n\n"
  ∷ "open import Agda.Builtin.Equality\n"
  ∷ "open import Data.Empty using (⊥; ⊥-elim)\n"
  ∷ "open import Data.Sum.Base using ([_,_]′)\n"
  ∷ "open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; subst)\n\n"
  ∷ "letp : {A B : Set} → A → (A → B) → B\n"
  ∷ "letp a k = k a\n\n"
  ∷ "proof : " ∷ proof-type p ∷ "\n"
  ∷ "proof " ∷ S.unwords (L.map proj₁ bs) ∷ " = " ∷ body ∷ [])

-- prove the goal of a hole, write the proof to the module named label, and
-- fail with the text that replaces the call: the explicit application of
-- the proof, or (explicit = false) apply-proof
keep-proof : Bool → Config → String → Hints → Term → TC ⊤
keep-proof explicit cfg label hints hole = do
  if module-part label then return tt
    else typeError (strErr ("not a name for a module: \"" S.++ label S.++ "\"") ∷ [])
  p ← hole-problem hints hole
  -- holes, if any, are left in the module, for the user to fill
  body ← prove cfg false "agda" (print-prog (P.Problem.smt p))
  here ← current-module
  let parts = proofs-module ∷ here L.++ [ label ]
  let m = S.intersperse "." parts
  let dir = S.intersperse "/" (proofs-root ∷ but-last parts)
  let path = dir S.++ "/" S.++ label S.++ ".agda"
  run "mkdir" ("-p" ∷ dir ∷ []) ""
  run "tee" [ path ] (proof-module m p body)
  ks ← mapM (printed ∘ proj₁) (P.Problem.keys p)
  let λs , args = goal-binders p
  let explicit-use = (if L.null λs then "" else "λ " S.++ S.unwords λs S.++ " → ")
                     S.++ S.unwords ("M.proof" ∷ ks L.++ args)
  let call = "apply-vampire-proof \"" S.++ label S.++ "\""
  typeError (L.map strErr
    ( ("The proof is written to " S.++ path S.++ ", module " S.++ m S.++ ".\n")
    ∷ (if explicit then "To use it, replace this call by\n\n  " S.++ explicit-use
       else "To use it, replace " S.++ call S.++ " by apply-proof M.proof, keeping the hints:\n\n  apply-proof M.proof <the hints>")
    ∷ ("\n    where import " S.++ m S.++ " as M\n\n")
    ∷ "(if the definition has a where block already, add the import to it)."
    ∷ (if explicit then "\nThe terms are printed as Agda prints them; if it does not accept one,"
                        S.++ "\ncorrect it, or use apply-vampire-proof." else "")
    ∷ []))
  where
    open Config cfg
    open import Function using (_∘_)
    mapM : ∀ {A B : Set} → (A → TC B) → List A → TC (List B)
    mapM f [] = return []
    mapM f (x ∷ xs) = _∷_ <$> f x <*> mapM f xs
    but-last : List String → List String
    but-last [] = []
    but-last (_ ∷ []) = []
    but-last (x ∷ xs) = x ∷ but-last xs

macro
  -- e.g.  by-vampire-with (record default-config { vampire-args = "-t" ∷ "60" ∷ [] }) hints
  by-vampire-with : Config → Hints → Term → TC ⊤
  by-vampire-with = run-vampire

  by-vampire : Hints → Term → TC ⊤
  by-vampire = run-vampire default-config

  -- prove, write the proof to a module, and fail with the text to use it:
  -- e.g.  print-vampire-proof "ze-uniq" hints
  print-vampire-proof-with : Config → String → Hints → Term → TC ⊤
  print-vampire-proof-with = keep-proof true

  print-vampire-proof : String → Hints → Term → TC ⊤
  print-vampire-proof = keep-proof true default-config

  -- the same, with apply-proof in the text
  apply-vampire-proof-with : Config → String → Hints → Term → TC ⊤
  apply-vampire-proof-with = keep-proof false

  apply-vampire-proof : String → Hints → Term → TC ⊤
  apply-vampire-proof = keep-proof false default-config

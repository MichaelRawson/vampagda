\subsection{\label{sec:agda-intro}The Agda Proof Assistant}

\begin{code}[hide]
module _ where
module Intro where
  open import Data.Nat hiding (_<_)
  open import Data.Unit
\end{code}

\todo[inline]{Agda and its logic, existing automation}

% What Agda is and its logic

Agda is a dependently‑typed functional programming language: it possesses
inductive families, which are comparable to Haskell’s GADTs, but whose
indices may be values as well as types.
Agda is also a proof assistant: it provides an interactive environment for
writing and checking formal proofs.  The system is based on intuitionistic
type theory, a foundational framework for constructive mathematics
developed by Per Martin‑L\"of.  It shares many characteristics with other
dependently‑typed proof assistants such as Rocq, Idris, or Lean.

% Algebraic data types
As an example of an algebraic data type, consider a type of binary trees,
\AD{Tree}, which has two constructors: \AC{leaf}, which takes no arguments,
and \AC{node}, which takes two arguments, both of type \AF{Tree}.  Functions
on such data types can be defined recursively; for instance, the function
\AF{size} is defined by pattern matching on the constructors.

\begin{mathpar}
\codeblock{\begin{code}
  data Tree : Set where
    leaf  : Tree
    node  : Tree → Tree → Tree
\end{code}
}
\and
\codeblock{\begin{code}
  size : Tree → ℕ
  size leaf        = 1
  size (node l r)  = 1 + size l + size r
\end{code}
}
\end{mathpar}
The true expressive power of Agda emerges when one defines dependent
types, such as the \AF{Path} type shown below.
\begin{mathpar}
\codeblock{\begin{code}
  data Path : Tree → Set where
    done   : ∀ {t}    → Path t
    left   : ∀ {l r}  → Path l → Path (node l r)
    right  : ∀ {l r}  → Path r → Path (node l r)
\end{code}
}
\and
\codeblock{\begin{code}
  length : ∀ {t} → Path t → ℕ
  length done       = 0
  length (left p)   = 1 + length p
  length (right p)  = 1 + length p
\end{code}
}
\end{mathpar}
The type is \emph{indexed} by \AD{Tree} and represents all valid paths in the
tree supplied as an argument.  It has three constructors: \AC{done},
signalling termination at the tree \AB{t}; and \AC{left} and \AC{right},
which descend into the left or right sub‑tree respectively, provided that
such sub‑trees exist.  As illustrated by the \AF{length} function, one can
compute over indexed data types using pattern matching in the same manner
as with ordinary algebraic data types.

% Needs work
Following the Curry–Howard correspondence, logical specifications can be
expressed as dependent types: a logical formula corresponds to a type, a
proof corresponds to a term inhabiting that type, and the formula is true
precisely when such a term exists.  A subtle point arises for predicates:
when a predicate is a proposition (\ie{} it has at most one inhabitant), the
logical proof and the Agda program are directly interchangeable.  For
example, consider the propositional predicates \AD{IsEven} and
\AD{\_<\_} defined below.
\begin{mathpar}
\codeblock{\begin{code}
  data IsEven : ℕ → Set where
    zero  : IsEven 0
    suc   : {n : ℕ}
          → IsEven n → IsEven (2 + n)
\end{code}
}
\and
\codeblock{\begin{code}
  data _<_ : ℕ → ℕ → Set where
    zero  : {n : ℕ}    → 0 < suc n
    suc   : {m n : ℕ}
          → m < n → (1 + m) < (1 + n)
\end{code}
}
\end{mathpar}
To incorporate equality into predicate logic we employ the familiar
definition
\begin{code}
  data _≡_ {A : Set} (x : A) : A → Set where
    refl : x ≡ x
\end{code}
which asserts that two terms are equal when they reduce to the same
normal form.  In this way we obtain an interpretation of predicate logic
with equality.
Note that for proof‑relevant Agda predicates such as \AF{Path}, there is no
exact analogue on the logical side of the correspondence.
% While such predicates can sometimes be handled, it is clear that automated theorem provers such as Vampire are unable to support them in full generality.
% MR: it's not *clear* to me. In fact the whole thing seems a bit fuzzy:
% I could imagine encodings get you a long way, perhaps all the way with enough effort - but then, is it what we asked for in the first place?

% Reflection Mechanism
One important feature that we shall exploit in this work is Agda’s
reflection mechanism: the ability to obtain a syntactic representation of
any internal term, analogous to quotation in Lisp.
Reflection was originally introduced to facilitate proof automation.
Because Agda does not provide a separate tactic language like Rocq or Lean,
reflection enables the implementation of tactics directly within Agda.
The typical workflow is to reflect the type of the term to be constructed,
apply an algorithm that builds an abstract syntax tree (AST) for the term,
and finally unquote the AST back into an Agda term.  The concluding
unquotation triggers type‑checking, guaranteeing that only well‑typed
objects can be produced.
Consider the following illustration:
\begin{code}[hide]
module R where
  open import Data.Nat
  open import Data.List
  open import Data.Product
  open import Data.Unit
  open import Reflection
  open Clause
  open Pattern
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
  pattern `ℕ        = def (quote ℕ) []
  pattern `zero     = con (quote zero) []
  pattern `suc x    = con (quote suc) (vArg x ∷ [])
  pattern _`+_ x y  = def (quote _+_) (vArg x ∷ vArg y ∷ [])
\end{code}
}
\and
\codeblock{\begin{code}
  foo : ℕ → ℕ
  unquoteDef foo = defineFun foo 
     ( clause [] (vArg `zero ∷ []) `zero
     ∷ clause (("x" , vArg `ℕ) ∷ [])
               (vArg (`suc (var 0)) ∷ [])
               (var 0 [] `+ var 0 []) ∷ [] )
\end{code}
}
\and
\codeblock{\begin{code}
  foo′ : ℕ → ℕ
  foo′ zero    = zero
  foo′ (suc x) = x + x
\end{code}
}
\end{mathpar}
\todo[inline]{Feels like you meant to say something here?}

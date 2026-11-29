\subsection{\label{sec:agda-intro}The Agda Proof Assistant}
\begin{code}[hide]
-- module papers.TYPES26.agda-intro where
module _ where
module Intro where
  open import Data.Nat hiding (_<_)
  open import Data.Unit
\end{code}

Agda is both a dependently typed functional programming language and a
proof assistant, offering an interactive environment for writing and
checking formal proofs.  It provides inductive families, analogous to
Haskell's GADTs, but with indices that may be values as well as types.
The system is founded on intuitionistic type theory, a framework for
constructive mathematics developed by Per Martin‑L\"of.  It shares many
characteristics with other dependently typed proof assistants such as
Rocq, Idris and Lean.  The following is a concise overview of the
constructs necessary for the remainder of the paper; accessible
introductions are available online.\footnote{See \url{https://agda.readthedocs.io/en/latest/getting-started/tutorial-list.html}.}

We begin with a simple algebraic data type: binary trees, \AD{Tree}, with
two constructors.  \AC{leaf} takes no arguments, while \AC{node} takes two
arguments, both of type \AF{Tree}.  Functions on such data types are
typically defined by recursion and pattern matching; for example:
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
Under the Curry–Howard correspondence one may view \AF{Tree} as a
primitive proposition whose values are its proofs; in our translation,
however, such simple data types will correspond to terms rather than to
logical propositions.

The key feature of Agda is dependent types.  The following \AF{Path} type is
indexed by a \AF{Tree} and represents all valid paths in the given tree:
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
\AD{Path} has three constructors that constrain the shape of its index:
\AC{done}, which signals termination at the tree \AB{t}; and \AC{left} and
\AC{right}, which descend into the left or right subtree respectively,
when such subtrees exist.  The quantifier ∀ allows omission of explicit
types for the quantified variables; arguments in braces are implicit and
are not supplied during application or pattern matching.  The dependent
function \AF{length} computes over \AF{Path} values in the same manner as
over ordinary algebraic data types.

Under Curry–Howard, dependent types such as \AF{Path} correspond to
predicates: the predicate holds precisely when the corresponding type is
inhabited.  A noteworthy distinction is that some Agda predicates are
proof‑relevant (they may have many distinct inhabitants), whereas logical
propositions are typically proof‑irrelevant.  Consequently, types like
\AF{Path} admit multiple inhabitants that a function such as \AF{length}
may distinguish; this behaviour has no exact analogue in traditional
predicate logic.

When a predicate is propositional (that is, it has at most one
inhabitant), the logical proof and the Agda programme are interchangeable.
We confine our attention in this work to such propositions.  As an
example, consider \AD{IsEven} and propositional equality:
\begin{mathpar}
\codeblock{\begin{code}
  data IsEven : ℕ → Set where
    zero  : IsEven 0
    suc   : ∀ {n} → IsEven n → IsEven (2 + n)
\end{code}
}
\and
\codeblock{\begin{code}
  data _≡_ {A : Set} (x : A) : A → Set
   where
    refl : x ≡ x
\end{code}
}
\end{mathpar}
Its only constructor \AC{refl} type-checks as a proof of
\AB{x}~\AD{≡}~\AB{y} when \AB{x} and \AB{y} are definitionally equal,
for instance, when they evaluate to the same term; other equations must be
proved.  We translate this type as logical equality.

Finally, Agda provides a reflection mechanism, which yields a syntactic
representation (an abstract syntax tree) of internal terms --- a facility
analogous to quotation in Lisp.  Reflection was introduced to support
proof automation.  Since Agda lacks a separate tactic language, as found
in Rocq or Lean, reflection permits tactics to be implemented directly in
Agda.  One can quote a term to obtain its AST, manipulate the AST as
required, and then unquote the AST to produce an Agda term; the ensuing
unquotation invokes type checking, thereby ensuring that only well‑typed
terms are constructed.  The sequel illustrates how reflection is used to
construct a function \AF{foo} from an AST so that it coincides exactly
with a specified reference definition \AF{foo′}.
\vskip 5pt % this is evil but the times are hard
\noindent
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
\codeblock{\begin{code}
  pattern `ℕ        = def (quote ℕ) []
  pattern `zero     = con (quote zero) []
\end{code}
}
%\and
\codeblock{\begin{code}
  pattern `suc x    = con (quote suc) (vArg x ∷ [])
  pattern _`+_ x y  = def (quote _+_) (vArg x ∷ vArg y ∷ [])
\end{code}
}

We first define four \AK{patterns}, which resemble function definitions
but may be used within pattern‑matching expressions, and then use them to
construct the AST shown below:
\vskip 5pt % yeah, this is evil too
%\and
\codeblock{\begin{code}
  foo : ℕ → ℕ
  unquoteDef foo = defineFun foo 
     ( clause [] (vArg `zero ∷ []) `zero
     ∷ clause (("x" , vArg `ℕ) ∷ []) (vArg (`suc (var 0)) ∷ [])
                                     (var 0 [] `+ var 0 []) ∷ [] )
\end{code}
}
%\and
\codeblock{\begin{code}
  foo′ : ℕ → ℕ
  foo′ zero    = zero
  foo′ (suc x) = x + x
\end{code}
}
%\end{mathpar}
%\todo[inline]{Feels like you meant to say something here?}

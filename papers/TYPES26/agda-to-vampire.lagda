\begin{code}[hide]
{-# OPTIONS --allow-exec #-}
-- Uncomment for interactive editing with no extra flags.
-- module papers.TYPES26.agda-to-vampire where

open import Relation.Binary.PropositionalEquality
open import Vampire
\end{code}

\subsection{\label{sec:agda-to-vampire}Translating Agda Goals to Horn Clauses}

From the user's point of view, the whole round trip is a single macro,
\AM{by-vampire}, which is placed where a proof is expected and is given a
list of \emph{hints}: lemmas in scope that \vampire may use.  As a running
example, we take groups, defined as an Agda record, that is, a dependent
tuple with named fields.  A group consists of a carrier \AR{V} with zero
\AR{ze}, addition \AR{\_+\_} and negation \AR{-\_}, and the axioms of
associativity, left neutrality of zero, and left inverses:
\begin{mathpar}
\codeblock{\begin{code}
record Grp : Set₁ where
  field
    V     : Set
    ze    : V
    _+_   : V → V → V
    -_    : V → V
\end{code}
}
\and
\codeblock{\begin{code}
    assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
    neutl : ∀ u → ze + u ≡ u
    negl  : ∀ u → (- u) + u ≡ ze
\end{code}
}
\end{mathpar}
(\AD{Grp} lives in \AD{Set₁}, as one of its fields is a type.)
Right neutrality and right inverses follow from these axioms; the proof in
\cref{sec:invoking} derives both along the way.
The uniqueness of the zero is proved, for any group, as follows:
\begin{code}
module _ (G : Grp) where
  open Grp G

  ze-uniq : ∀ u v → u + v ≡ v → u ≡ ze
  ze-uniq = by-vampire (neutl ∷ negl ∷ assoc ∷ [])
\end{code}
The anonymous module makes \AB{G} a parameter of every definition in it,
and \AK{open}~\AD{Grp}~\AB{G} brings the fields of \AB{G} into scope, so
that \AR{\_+\_} stands for \AR{Grp.\_+\_}~\AB{G}.
Agda's own proof search does not find this proof, but \vampire finds one
instantly.\footnote{Further group lemmas are proved similarly
 in the supplementary material (\texttt{Example.agda}, \texttt{Harder.agda}).}
The macro proceeds in four stages:
(i) it reflects the goal and the hints, and collects the symbols that they
mention;
(ii) it checks that all of these lie within the supported fragment;
(iii) it prints them as a first-order problem and runs \vampire on it;
and
(iv) it turns \vampire's proof into an Agda term, which fills the hole.
The problem is written in the SMT-LIB~\cite{smtlib} input format,
rather than TPTP~\cite{tptp}, because SMT-LIB can express datatypes.
This section describes the first three stages; the last one is the
subject of \cref{sec:proof-transform,sec:vampire-to-agda,sec:back-in-agda}.

Unlike Foster and Struth~\cite{struth-agda-atp}, who characterise the
fragment strictly, we prioritise ease of use: the translation is done by
reflection, and the user only names the hints.  This costs nothing in
soundness: the term that comes back is type-checked by Agda like any other,
so a mistake in the translation can only make the method fail, never
accept a false statement.

\paragraph*{Reflection}
Using Agda's reflection API, the macro obtains the normalised type of the
hole and the hints, which are passed in a list of their own type
\AD{Hints}, as they may have arbitrary types.  These types are read as
formulae, and the macro builds the transitive closure of the types,
variables and definitions that they use: everything \vampire has to know
about.

\paragraph*{Symbols}
The simplest way to build this closure would be to follow every name
through the reflection API until reaching postulates and datatypes.
This does not work, because the reflection API always gives a global view
of a term: inside the module above, the goal of \AF{ze-uniq} is stated over
the projection \AR{Grp.\_+\_} applied to the module parameter \AB{G}.
Following \AR{Grp.\_+\_} leads to the record type \AD{Grp}, whose fields
depend on each other, which \vampire cannot express.  Record fields in
general, and lemmas of parametrised modules seen from outside, raise the
same problem.

Instead, the macro decides what counts as a symbol.  In an application
$h~a_1 \ldots a_n$, where the head $h$ is a defined name, a constructor or
a variable of the context, the arguments are split into \emph{parameters}
$a_1 \ldots a_j$ and proper arguments $a_{j+1} \ldots a_n$.  The symbol
stands for the term $h~a_1 \ldots a_j$, which we call its \emph{key}, and
is applied to the proper arguments.  An argument has to be a parameter if it
is implicit or an instance argument, if the rest of the type of $h$ depends
on it, or if it is a type or a function; $a_j$ is the last such argument,
and a key must not mention the variables bound in the formula.  For example,
with the opaque names \texttt{zf0}, \ldots{} of the translation below:
\begin{center}
\begin{tabular}{lll}
term & key & symbol applied \\\hline
\AR{Grp.\_+\_}~\AB{G}~\AB{x}~\AB{y} & \AR{Grp.\_+\_}~\AB{G} & \texttt{zf0 x y} \\
\AF{map}~\AB{f}~\AB{xs} & \AF{map}~\{\AB{A}\}~\{\AB{B}\}~\AB{f} & \texttt{zf3 xs} \\
\AB{f}~\AB{x}, for a local variable \AB{f} & \AB{f} & \texttt{zf4 x}
\end{tabular}
\end{center}
Here \AF{map} applies a function \AB{f}~:~\AB{A}~$\to$~\AB{B} to every
element of a list.  Thus record fields, module parameters and lemmas of
applied modules become ordinary function symbols, with no special
treatment.\footnote{See, for instance, the Softmax example in the
supplementary material.}  Each distinct key is one symbol, so \AF{map}~\AB{f} and
\AF{map}~\AB{g} are different symbols.
This splitting is a heuristic: it is our practical answer to what the
reflection API offers, and we cannot guarantee that every goal with a
first-order reading is recognised as one.  It does, however, handle all of
our examples.

\paragraph*{Closure}
The closure then follows the keys, not the names, under two rules.
A datatype brings its constructors and the types of their arguments.
A function defined by pattern matching brings the types in its signature
and its clauses, each as a further hint, proved by \AC{refl}: normalisation
already unfolds the function in the goal, but \vampire may need new
instances of the left-hand sides.  The type of a clause hint is built from
the clause itself, as normalising it would make it trivial; a catch-all
clause, which only holds where the clauses before it do not match, is left
out.
Each round only adds keys that occur in the files being checked, of which
there are finitely many, so a fixed point is reached.  This is also one
reason to exclude datatypes with parameters: for a nested datatype with
constructors \AC{leaf}~:~\AB{A}~$\to$~\AD{T}~\AB{A} and
\AC{node}~:~\AD{T}~(\AB{A}~\AD{×}~\AB{A})~$\to$~\AD{T}~\AB{A}, the types
\AD{T}~\AB{A}, \AD{T}~(\AB{A}~\AD{×}~\AB{A}), \ldots{} never end.

For instance, addition on Peano naturals is translated as shown in the
comments (here and below, with readable names in place of the opaque ones
that the macro generates):
\begin{code}[hide]
module _ where
module Ex where
\end{code}
\begin{code}
  data Nat : Set where           -- (declare-datatypes ((nat 0))
    zero : Nat                   --   (((zero)
    suc  : (n : Nat) → Nat       --     (suc (suc-sel0 nat)))))

  add : Nat → Nat → Nat          -- (declare-fun add (nat nat) nat)
  add zero x = x                 -- (assert (! (forall ((x nat))
                                 --            (= (add zero x) x)) :named add-1))
  add (suc x) y = suc (add x y)  -- (assert (! (forall ((x nat) (y nat))
                                 --            (= (add (suc x) y) (suc (add x y))))
                                 --  :named add-2))
\end{code}
All datatypes of a problem are declared together, so they may be mutually
defined.  \vampire knows that constructors are injective and pairwise
distinct, so the macro also generates these lemmas, proved by
pattern-matching $\lambda$s, for the proof translation to use: \eg{}
\AC{suc}~\AB{x} \AD{≡} \AC{suc}~\AB{y} $\to$ \AB{x} \AD{≡} \AB{y}, and
\AC{zero} \AD{≡} \AC{suc}~\AB{x} $\to$ \AD{⊥}, where \AD{⊥} is the empty
type.  The latter are the only clauses of a problem that are not definite;
their conclusion \AD{⊥} becomes $R$ (\cref{sec:proof-transform}) by the
elimination rule of \AD{⊥}.

\paragraph*{Conformity checks}
The fragment, which makes the observation at the start of this section
precise, is the following; outside it, the translation stops with an error
that says which part of the formula is the problem.
\begin{itemize}
\item The goal and every hint must have the shape
$\forall \bar{x} \to A_1 \to \ldots \to A_k \to B$, so they are Horn
clauses.  The hypotheses $A_i$ and the conclusion $B$ are atomic: either
equations $s \equiv t$ or atoms $P~t_1 \ldots t_m$ of a predicate
$P : S_1 \to \ldots \to S_m \to \AD{Set}$, such as \AD{NonZero}~\AB{x},
which \vampire sees as a function into \texttt{Bool}.
\item The variables $\bar{x}$ range over \emph{first-order types}: types
that are not function types, and that do not depend on the variables bound
in the formula.  So \AD{V} or the natural numbers \AD{ℕ} are fine, but
the type \AD{Vec}~\AD{V}~\AB{n} of vectors of length \AB{n} is not, when
\AB{n} is one of the $\bar{x}$.
\item Symbols must have types that are functions between first-order
types.  With the parameters in the key, this holds in practice for
postulates, definitions, module parameters, record fields, local variables
and lemmas of applied modules.
\item A hint whose type is a definition is unfolded first.  For example,
the standard library defines \AF{Commutative}~\AF{\_*\_} as
$\forall~x~y \to x * y \equiv y * x$, so a hint of type
\AF{Commutative}~\AF{\_*\_} can be used as it is.
\item A datatype without parameters or indices, whose constructors only
take arguments of first-order types, becomes a datatype for \vampire.
Every other type, such as the type \AD{List}~\AD{V} of lists over \AD{V},
becomes an uninterpreted sort.
\vampire does support some kinds of polymorphic datatypes (including \AD{List}),
but we did not yet investigate these.
\end{itemize}
Disjunctions, negations and existentials are not supported, and neither is
case analysis on datatypes.  We come back to these in \cref{sec:discussion}.

\paragraph*{Translation}
The formulae are translated into an Agda representation of the part of
SMT-LIB that we need, and printed.  Every key gets an opaque name
(\texttt{zs0} for the first type, \texttt{zf0} for the first function,
\texttt{za0} for the first hint, and so on), recorded in a table.
\vampire would accept Agda's names, Unicode and mixfix included, but most
keys are not names: they are applications such as \AR{Grp.\_+\_}~\AB{G},
or variables of the context, which cannot be printed into the proof and
read back where the hole is.  Instead, the proof is a closed term,
abstracted over the opaque names, whose type the problem records as Agda
text.  For \AF{ze-uniq}, this type is
\[
\begin{array}{l}
(\texttt{zs0} : \AD{Set}) \to
(\texttt{zf0} : \texttt{zs0} \to \texttt{zs0} \to \texttt{zs0}) \to \cdots \to
(\texttt{za0} : \forall~\texttt{zb0} \to \texttt{zf0}~\texttt{zf2}~\texttt{zb0} \equiv \texttt{zb0}) \to \cdots \\
\quad \to (\texttt{zk0}~\texttt{zk1} : \texttt{zs0}) \to
(\texttt{zh0} : \texttt{zf0}~\texttt{zk0}~\texttt{zk1} \equiv \texttt{zk1}) \to
\texttt{zk0} \equiv \texttt{zf2}
\end{array}
\]
binding the types, the functions (each constructor followed by its
lemmas), the hints, and the variables and hypotheses of the goal.  Printing
this type is safe, as all the names in it are ours.  The proof is later
applied to the keys and to the variables and hypotheses of the goal
(\cref{sec:back-in-agda}).

In the problem, the variables and hypotheses of the goal become constants
(\texttt{zk}) and named assumptions (\texttt{zh}), and its conclusion is
asserted with
\texttt{assert-not}\footnote{\texttt{(assert-not F)} is a Vampiric extension with the same semantics as \texttt{(assert (not F))}, but with the additional effect of marking \texttt{F} as a goal for \vampire's internal heuristics.}.
A hint $A_1 \to \ldots \to A_k \to B$ is given to \vampire as the clause
\texttt{(or (not $A_1$) \ldots{} (not $A_k$) $B$)}, so that \vampire need
not clausify it, a step that the proof translation would not handle.
For \AF{ze-uniq}, the problem is the following, where \texttt{V} stands
for \AR{Grp.V}~\AB{G}, \texttt{plus} for \AR{Grp.\_+\_}~\AB{G}, and so on:
\begin{Verbatim}[fontsize=\small]
(declare-sort V 0)
(declare-fun plus (V V) V)
(declare-fun neg (V) V)
(declare-const ze V)
(assert (! (forall ((x V)) (= (plus ze x) x)) :named neutl))
(assert (! (forall ((x V)) (= (plus (neg x) x) ze)) :named negl))
(assert (! (forall ((x V) (y V) (z V))
                   (= (plus (plus x y) z) (plus x (plus y z)))) :named assoc))
(declare-const u V)
(declare-const v V)
(assert (! (= (plus u v) v) :named e))
(assert-not (! (= u ze) :named ze-uniq))
\end{Verbatim}

\begin{code}[hide]
-- Uncomment for interactive editing with no extra flags.
-- module papers.ITP26.agda-to-vampire where

open import Relation.Binary.PropositionalEquality hiding ([_])
open import Data.String using (String)
open import Data.List
open import Extract
open import Smt
\end{code}



% TODO(artem) Rename this file, this is not an example anymore.
\subsection{\label{sec:agda-to-vampire}Translating Agda Terms to Horn Clauses}

The translation of Agda formulae proceeds in three conceptual stages:
(i) reflecting the user‑defined definitions;
(ii) checking that these definitions lie within the supported language fragment; and
(iii) converting the reflected terms to an input language \vampire supports.
We chose SMT-LIB~\cite{smtlib} as it can express datatypes.
Unlike the strict fragment characterisation employed by Foster and Struth~\cite{struth-agda-atp},
we prioritise ease of use.  Consequently we rely on Agda's reflection
facilities rather than on labour‑intensive manual encodings.  This apparent
laxity is justified as the overall process of finding a valid proof may
fail.  There is no guarantee that the
back‑end ATP will discover a proof; even if a proof is found, the
translated proof may be unsound, which is why the imported proof must be
type‑checked, which may itself fail.  Moreover, as our integration evolves,
this modular approach facilitates experimentation with new features.


\paragraph*{Reflection}
\todo[inline]{(For Artem): Explain that these are based on reflections that
traverse the internal representaiton of Agda terms}
We provide a collection of macros that accept the name of an Agda definition
and emit a \vampire‑compatible representation.  In particular:
\begin{description}
\item[\AM{kty}] declares a new sort to \vampire.
\item[\AM{kdata}] translates an inductive algebraic
data type (without parameters or indices) into a built‑in datatype declaration,
handling constructors and ensuring well‑foundedness, thereby enabling inductive reasoning.
\item[\AM{kfun}] converts functions given by pattern‑matching equations
into a function symbol with the appropriate type signature, together with
clauses that become axioms.
\end{description}
To illustrate, consider addition on Peano‑encoded natural numbers:
\begin{code}[hide]
module _ where
module Ex where
\end{code}
\begin{code}
  data Nat : Set where           -- (declare-datatype nat 
    ze : Nat                     --  ((ze)
    su : (n : Nat) → Nat         --   (su (n nat)))) 

  add : Nat → Nat → Nat          -- (declare-fun add (nat nat) nat)
  add ze x = x                   -- (assert (! (forall ((x nat)) 
                                 --            (= (add ze x) x)) :named add-clause-1))
  add (su x) y = su (add x y)    -- (assert (! (forall ((x nat)(y nat))
                                 --            (= (add (su x) y) (su (add x y))))
                                 --  :named add-clause-2))
\end{code}
\todo[inline]{(For Artem): Explain the :named bit}
Stated theorems (\eg{} some facts about natural numbers) can be turned
into an axiom using the \AM{kthm} macro; this simply translates the type into an assertion.
Note that we do not verify the existence of a proof --- we only inspect the type.
Finally, the \AM{kgoal} macro is used to translate goals that we wish
to prove.


\paragraph*{Conformity checks}
The macros above impose several constraints on the shape of the supplied
datatypes and functions.  If these constraints are violated, the translation
aborts with an error. Specifically:
\begin{itemize}
\item For inductively defined datatypes, parameters
or indices are not permitted.  Although \vampire offers limited support for
parametrised types such as polymorphic lists, we currently do not
handle them.
\item For functions we demand arguments of simple, non‑dependent types, thereby
precluding the construction of dependent $\Pi$‑types\todo{you'll get a $\Pi$-type though, right? Just not a really weird one.}.
\item For theorems we enforce that the overall type resides in the Horn
fragment.  Consequently, the type may contain a mixture of named arguments of
simple datatypes and propositional components that reference variables of
simple types, while the right‑hand side must be a proposition.  At present the
only supported proposition is propositional equality\footnote{although there is no theoretical difficulty in supporting other relations}, which implicitly means
that we assume UIP\todo{what's UIP?} in Agda.
\item Goals, like theorems, must be in Horn form.  During translation we
convert all premises of the goal into named constants and negate the right‑hand
side using \texttt{assert‑not}\footnote{\texttt{(assert-not F)} is a Vampiric extension with the same semantics as \texttt{(assert (not F))}, but with the additional effect of marking \texttt{F} as a goal for \vampire's internal heuristics}.
\end{itemize}


\paragraph*{Translation}
The macros generate a compact S‑expression‑like\todo{SMT-LIB?} abstract syntax tree, which is
subsequently rendered as a string.  This string is fed to \vampire; the
resulting proof is processed by the proof‑converter described in
Section~\ref{sec:vampire-to-agda} and finally emitted as Agda code.

\paragraph*{Example}
To demonstrate the workflow, we consider a rudimentary theory of vector spaces
comprising a zero vector \AF{ze}, addition \AF{\_+\_}, and negation \AF{-\_},
together with three axioms: associativity of addition, left‑hand neutrality of
zero, and left‑hand inverse for addition:
\begin{mathpar}
\codeblock{\begin{code}
postulate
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
These declarations suffice to state the uniqueness of the zero vector,
expressed by the following theorem (the proof will be obtained from \vampire):
\begin{code}
ze-uniq : ∀ u v → (e : u + v ≡ v) → u ≡ ze
\end{code}
To obtain the goal we first extract the type \AF{V}, the types of the
functions \AF{\_+\_}, \AF{-\_} and the constant \AF{ze} (treated as a nullary
function).  We then supply the three axioms and finally specify the goal to be
proved.  As can be seen, only the names of the definitions need to be provided;
the rest of the conversion is performed automatically by the reflection machinery:
\begin{code}
ze-uniq-v : String
ze-uniq-v = print-prog  (kty V
                         ∷ kfun-ty _+_ ∷ kfun-ty -_ ∷ kfun-ty ze
                         ∷ kthm neutl  ∷ kthm negl  ∷ kthm assoc
                         ∷ kgoal ze-uniq ∷ [])
\end{code}
Evaluating \AF{ze‑uniq‑v} yields the following SMT-LIB:
\begin{Verbatim}[fontsize=\small]
(declare-sort vec.V 0)
(declare-fun vec._+_ (vec.V vec.V) vec.V)
(declare-fun vec.-_ (vec.V) vec.V)
(declare-const vec.ze vec.V)
(assert (! (forall ((u vec.V))
                    (= (vec._+_ (vec.ze ) u) u)) :named vec.neutl))
(assert (! (forall ((u vec.V))
                    (= (vec._+_ (vec.-_ u) u) (vec.ze ))) :named vec.negl))
(assert (! (forall ((u vec.V) (v vec.V) (w vec.V))
                    (= (vec._+_ (vec._+_ u v) w) (vec._+_ u (vec._+_ v w))))
                    :named vec.assoc))
(declare-const u vec.V)
(declare-const v vec.V)
(assert (! (forall () (= (vec._+_ u v) v)) :named e))
(assert-not (! (= u (vec.ze )) :named vec.ze-uniq))
\end{Verbatim}
The required proof is non‑trivial and is not discovered by Agda's built‑in
automatic proof search.
\vampire, however, finds a correct proof instantly.

\begin{code}[hide]
ze-uniq u v e = vampagda-f93 where
  vampagda-f1 : ∀ (x0 : V) → (_+_ ze x0) ≡ x0
  vampagda-f1 x0 = (neutl x0)
  vampagda-f2 : ∀ (x0 : V) → (_+_ (-_ x0) x0) ≡ ze
  vampagda-f2 x0 = (negl x0)
  vampagda-f3 : ∀ (x0 : V) (x1 : V) (x2 : V) → (_+_ (_+_ x0 x1) x2) ≡ (_+_ x0 (_+_ x1 x2))
  vampagda-f3 x0 x1 x2 = (assoc x0 x1 x2)
  vampagda-f4 : (_+_ u v) ≡ v
  vampagda-f4 = e
  vampagda-f6 : u ≡ ze → u ≡ ze
  vampagda-f6 l0 = l0
  vampagda-f7 : ze ≡ u → u ≡ ze
  vampagda-f7 l0 = (vampagda-f6 (sym l0))
  vampagda-f8 : ∀ (x0 : V) → (_+_ ze x0) ≡ x0
  vampagda-f8 x0 = (vampagda-f1 x0)
  vampagda-f9 : ∀ (x0 : V) → ze ≡ (_+_ (-_ x0) x0)
  vampagda-f9 x0 = (sym (vampagda-f2 x0))
  vampagda-f10 : ∀ (x0 : V) (x1 : V) (x2 : V) → (_+_ x1 (_+_ x2 x0)) ≡ (_+_ (_+_ x1 x2) x0)
  vampagda-f10 x0 x1 x2 = (sym (vampagda-f3 x1 x2 x0))
  vampagda-f11 : v ≡ (_+_ u v)
  vampagda-f11 = (sym vampagda-f4)
  vampagda-f12 : ze ≡ u → u ≡ ze
  vampagda-f12 l0 = (vampagda-f7 l0)
  vampagda-f14 : ∀ (x0 : V) (x1 : V) → (_+_ (-_ x0) (_+_ x0 x1)) ≡ (_+_ ze x1)
  vampagda-f14 x0 x1 = (trans (vampagda-f10 x1 (-_ x0) x0) (cong (λ ❌ → (_+_ ❌ x1)) (sym (vampagda-f9 x0))))
  vampagda-f16 : ∀ (x0 : V) → (_+_ v x0) ≡ (_+_ u (_+_ v x0))
  vampagda-f16 x0 = (trans (cong (λ ❌ → (_+_ ❌ x0)) vampagda-f11) (sym (vampagda-f10 x0 u v)))
  vampagda-f17 : ∀ (x0 : V) (x1 : V) → (_+_ (-_ x0) (_+_ x0 x1)) ≡ x1
  vampagda-f17 x0 x1 = (trans (vampagda-f14 x0 x1) (vampagda-f8 x1))
  vampagda-f21 : ∀ (x0 : V) → (_+_ (-_ (-_ x0)) ze) ≡ x0
  vampagda-f21 x0 = (trans (cong (λ ❌ → (_+_ (-_ (-_ x0)) ❌)) (vampagda-f9 x0)) (vampagda-f17 (-_ x0) x0))
  vampagda-f22 : ∀ (x0 : V) (x1 : V) → (_+_ x1 x0) ≡ (_+_ (-_ (-_ x1)) x0)
  vampagda-f22 x0 x1 = (trans (sym (vampagda-f17 (-_ x1) (_+_ x1 x0))) (cong (λ ❌ → (_+_ (-_ (-_ x1)) ❌)) (vampagda-f17 x1 x0)))
  vampagda-f27 : ∀ (x0 : V) → (_+_ x0 ze) ≡ x0
  vampagda-f27 x0 = (trans (vampagda-f22 ze x0) (vampagda-f21 x0))
  vampagda-f56 : ∀ (x0 : V) → ze ≡ (_+_ x0 (-_ x0))
  vampagda-f56 x0 = (trans (vampagda-f9 (-_ x0)) (sym (vampagda-f22 (-_ x0) x0)))
  vampagda-f87 : ze ≡ (_+_ u ze)
  vampagda-f87 = (trans (trans (cong (λ ❌ → ❌) (vampagda-f56 v)) (vampagda-f16 (-_ v))) (cong (λ ❌ → (_+_ u ❌)) (sym (vampagda-f56 v))))
  vampagda-f88 : ze ≡ u
  vampagda-f88 = (trans vampagda-f87 (vampagda-f27 u))
  vampagda-f93 : u ≡ ze
  vampagda-f93 = (vampagda-f12 vampagda-f88)
\end{code}



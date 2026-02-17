\begin{code}[hide]
-- Uncomment for interactive editing with no extra flags.
-- module papers.ITP26.example where

open import Relation.Binary.PropositionalEquality hiding ([_])
\end{code}



% TODO(artem) Rename this file, this is not an example anymore.
\subsection{\label{sec:agda-to-vampire}Translating Agda Terms to Horn Clauses}

\todo[inline]{(Artem)Explain the checking process of the goal,
translation of axioms, functions and data types.  Not too many
technical details, but general shape of what is allowed.  And
what happens if the goal is not supported.

How do we decide whether to translate to data or proposition
(vampire sense).}

\todo[inline]{How exactly is this done? No practical machinery etc yet, just theory.}

Here is a very rudimentary theory of vector spaces, containing just a
definition of the zero vector \AF{ze}, addition \AF{\_+\_} and negation \AF{-\_},
together with three theorems: associativity of addition, left‑hand neutrality
of zero and left‑hand inverse for addition.
\begin{code}
postulate
  V     : Set
  ze    : V
  _+_   : V → V → V
  -_    : V → V

  assoc : ∀ u v w → (u + v) + w ≡ u + (v + w)
  neutl : ∀ u → ze + u ≡ u
  negl  : ∀ u → (- u) + u ≡ ze
\end{code}


These definitions are sufficient to prove the uniqueness of zero, expressed by
the following theorem. For the moment we merely declare the statement; the
proof will be obtained via Vampire.
\begin{code}
ze-uniq : ∀ u v → (e : u + v ≡ v) → u ≡ ze
\end{code}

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
 
open import Data.String using (String)
open import Data.List
open import Extract
open import Smt
\end{code}

To extract the goal we first retrieve the type \AF{V}, the types of the
functions \AF{\_+\_}, \AF{-\_} and the constant \AF{ze} (treated as a nullary
function). We then supply the three theorems, and finally specify the goal that
we wish to prove. Note that only the names of the definitions need to be
provided; the conversion into Vampire syntax is carried out by the reflection
machinery.
\begin{code}
ze-uniq-v : String
ze-uniq-v = print-prog (kty V
                        ∷ kfun-ty _+_ ∷ kfun-ty -_ ∷ kfun-ty ze
                        ∷ kthm neutl  ∷ kthm negl  ∷ kthm assoc
                        ∷ kgoal ze-uniq ∷ [])
\end{code}

Evaluating \AF{ze‑uniq‑v} yields the following definitions that can be directly
passed to Vampire:
\begin{Verbatim}
(declare-sort vec.V 0)
(declare-fun vec._+_ (vec.V vec.V) vec.V)
(declare-fun vec.-_ (vec.V) vec.V)
(declare-const vec.ze vec.V)
(assert (! (forall ((u vec.V)) (= (vec._+_ (vec.ze ) u) u)) :named vec.neutl))
(assert (! (forall ((u vec.V)) (= (vec._+_ (vec.-_ u) u) (vec.ze ))) :named vec.negl))
(assert (! (forall ((u vec.V) (v vec.V) (w vec.V)) (= (vec._+_ (vec._+_ u v) w) (vec._+_ u (vec._+_ v w)))) :named vec.assoc))
(declare-const u vec.V)
(declare-const v vec.V)
(assert (! (forall () (= (vec._+_ u v) v)) :named e))
(assert-not (! (= u (vec.ze )) :named test.thm))
\end{Verbatim}



\begin{code}[hide]
--module papers.ITP26.running-example where

open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
import Algebra.Structures as AlgebraStructures
import Algebra.Definitions as AlgebraDefinitions
module _ where
\end{code}

\section{\label{sec:running}Case Study}

To illustrate the practicality of the proposed Agda–Vampire integration 
we present a running example drawn from a real‑world formalisation effort.
The problem was selected because of:
\begin{description}
  \item[practical relevance] --- it arose during one of our own formalisation
    projects;
  \item[non‑triviality] --- the built‑in proof search was unable to discharge
    neither of the goal, and a seasoned Agda developer required roughly two days
    to complete the proof (available in supplementary materials as
    \texttt{ICplx.agda});
  \item[structure amenable to automation] --- the difficulty lies primarily in
    mechanically assembling the constituent lemmas, whereas the underlying
    mathematical insight is comparatively straightforward.  Consequently, the
    primary aim is not to discover novel proof structure but to automate the
    tedious goal‑discharge phase.
\end{description}
When formalising Fast Fourier Transform (FFT) algorithms and proving their
correctness, we wish to abstract away from the classical presentation that
relies on complex numbers.  Instead we aim to generalise the algorithm to any
commutative ring equipped with roots of unity.  As a sanity check we must
verify that our chosen axioms behave correctly for the familiar case of complex
numbers and their roots of unity. To this end we first introduce an axiomatic
theory of the reals together with elementary trigonometry.  From these
foundations we derive the conventional representation of complex numbers as
ordered pairs of reals and define roots of unity via complex exponentiation.
Finally we employ our system to confirm that this encoding satisfies the
required properties.

We begin by declaring the interface that captures the algebraic operations and
their associated laws.  The module Interface introduces a carrier set \AF{F}
together with addition, negation, multiplication, distinguished constants
\AF{𝟘ᶠ} and \AF{𝟙ᶠ}, and a primitive for roots of unity, \AF{-ωᶠ}.  The latter
takes two natural numbers $n$ and $k$ and denotes the primitive $n$-th root of
unity raised to the $k$-th power.  Because roots of unity are traditionally
defined only for $n>0$, we adopt the convention where \AF{-ωᶠ} $n$ denotes
$(n+1)$-th root of unty.  In other words we (morally) interpret \AF{-ωᶠ} \AB{n}
\AB{k} as $\exp ({-i2πk} / (1 + n))$ thereby avoiding the degenerate case
$n=0$.
\begin{code}[hide]
module Interface where
  postulate
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
    𝔽     : Set
    _+ᶠ_  : 𝔽 → 𝔽 → 𝔽
    -ᶠ_   : 𝔽 → 𝔽
    _*ᶠ_  : 𝔽 → 𝔽 → 𝔽
    𝟘ᶠ    : 𝔽
    𝟙ᶠ    : 𝔽
    -ωᶠ   : (n : ℕ) → (k : ℕ) → 𝔽
\end{code}
\begin{code}[hide]
  infix  8 -ᶠ_
  infixl 7 _*ᶠ_
  infixl 6 _+ᶠ_
  open AlgebraDefinitions {A = 𝔽} _≡_
  variable
    x y z : ℕ
  infixl 6 _+ⁿ_
  infixl 7 _*ⁿ_
  _+ⁿ_ = ℕ._+_
  _*ⁿ_ = ℕ._*_
  postulate
\end{code}
}
\and
\codeblock{\begin{code}
    +ᶠ-assoc    : Associative _+ᶠ_
    +ᶠ-comm     : Commutative _+ᶠ_
    +ᶠ-idl      : LeftIdentity 𝟘ᶠ _+ᶠ_
    +ᶠ-inv      : LeftInverse 𝟘ᶠ -ᶠ_ _+ᶠ_
    *ᶠ-assoc    : Associative _*ᶠ_
    *ᶠ-comm     : Commutative _*ᶠ_
    *ᶠ-idl      : LeftIdentity 𝟙ᶠ _*ᶠ_
    *ᶠ-+ᶠ-dist  : _*ᶠ_ DistributesOverˡ _+ᶠ_
\end{code}
}
\end{mathpar}
The right-hand side records the algebraic laws required for \AF{𝔽} to
constitute a commutative ring.  These names used in types are defined
in Agda's standard library and expand to the expected formulations.
For instance \AF{Commutative} \AF{\_+ᶠ\_} expands to: ∀ \AB{x} \AB{y} →
\AB{x} \AF{+ᶠ} \AB{y} \AF{≡} \AB{y} \AF{+ᶠ} \AB{x}.

We now postulate the properties of \AF{-ωᶠ} that stem from the algebra
of exponents.  Interpreting $z = e^{-2\pi}$, the intended equalities are:
$$
  z^{0/x} = 1\qquad
  z^{yx/x} = 1\qquad
  z^{xz/xy} = z^{z/y}\qquad
  z^{(y + z)/x} = z^{y/x}z^{z/x}
$$
Because of our encoding, these statements must be expressed in a slightly more
involved form, which we capture in the following Agda types. These lemmas
constitute the logical backbone of the subsequent development.
\begin{code}
    ω-x-0    :  -ωᶠ x 0 ≡ 𝟙ᶠ                      
    ω-x-yx   :  -ωᶠ x ((1 +ⁿ x) *ⁿ y) ≡ 𝟙ᶠ     
    ω-xy-xz  :  -ωᶠ (x +ⁿ y +ⁿ (x *ⁿ y)) ((1 +ⁿ x) *ⁿ z) ≡ -ωᶠ y z
    ω-x-y+z  :  -ωᶠ x (y +ⁿ z) ≡ -ωᶠ x y *ᶠ -ωᶠ x z
\end{code}

Next, on the left we introduce an axiomatic theory of the real numbers.  The signature
includes the usual arithmetic operations, a primitive embedding of natural
numbers \AF{ι}, a unary minus, an multiplicative ``inverse'' operation \AF{inv}
which should be thought of as $\AF{inv}\ x = 1/(1 + x)$, and the elementary
trigonometric functions \AF{sin} and \AF{cos}.  In the middle we we define derived
operations: binary subtraction through unary minus, ``division'' through \AF{inv}
and the notions of zero and one through \AF{ι}.  After that we define properties of
injection \AF{ι}. On the right we require reals to be a commutative ring.
\begin{code}[hide]
postulate
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
  ℝ      : Set
  π      : ℝ
  _+_    : ℝ → ℝ → ℝ
  _*_    : ℝ → ℝ → ℝ
  ι      : ℕ → ℝ
  -_     : ℝ → ℝ
  inv    : ℕ → ℝ
  sin    : ℝ → ℝ
  cos    : ℝ → ℝ
\end{code}
\begin{code}[hide]
infixl 6 _-_
infixl 6 _+_
infixl 6 -_
infixl 10 _*_
infixl 10 _/_
open AlgebraDefinitions {A = ℝ} _≡_

variable
  x y z : ℝ
  m n k : ℕ

infixl 6 _+ⁿ_
infixl 7 _*ⁿ_
_+ⁿ_ = ℕ._+_
_*ⁿ_ = ℕ._*_
_-_ : ℝ → ℝ → ℝ
_/_ : ℝ → ℕ → ℝ
\end{code}
}
%\and
\codeblock{
\begin{AgdaSuppressSpace}
\begin{code}
a - b = a + (- b)
𝟘 = ι 0
𝟙 = ι 1
a / n = a * inv n
\end{code}
\begin{code}[hide]
postulate
\end{code}
\begin{code}
  inv-* : ι (1 +ⁿ n) * inv n ≡ 𝟙
  ι-inj : ι n ≡ ι m → m ≡ n
  ι-+ : ι (m +ⁿ n) ≡ ι m + ι n
  ι-* : ι (m *ⁿ n) ≡ ι m * ι n
\end{code}
\end{AgdaSuppressSpace}
}
%\and
\codeblock{\begin{code}
  +-assoc : Associative _+_
  +-comm : Commutative _+_
  +-idl : LeftIdentity 𝟘 _+_
  +-invl : LeftInverse 𝟘 -_ _+_
  *-assoc : Associative _*_
  *-comm : Commutative _*_
  *-idl : LeftIdentity 𝟙 _*_
  *-+-distl : _*_ DistributesOverˡ _+_
\end{code}
}
\end{mathpar}
The trigonometric equalities that follow are sufficient to derive the
usual identities for complex exponentiation:
\begin{mathpar}
\codeblock{\begin{code}
  sin[-x]  : sin (- x) ≡ - sin x
  cos[-x]  : cos (- x) ≡   cos x
  sin[2πn] : sin (ι 2 * π * ι n) ≡ 𝟘
\end{code}
}
\codeblock{\begin{code}
  cos[2πn] : cos (ι 2 * π * ι n) ≡ 𝟙
  sin[x+y] : sin (x + y) ≡ sin x * cos y + cos x * sin y
  cos[x+y] : cos (x + y) ≡ cos x * cos y - sin x * sin y
\end{code}
}
\end{mathpar}

Having prepared the real and trigonometric infrastructure, we implement complex
numbers as ordered pairs of reals and define the usual arithmetic operations.
Complex exponentiation is defined via the Euler formula, and roots of unity
are obtained by applying this function to the appropriate angle.  Note that
our ``division'' by $n$ aligns with the desired definition of
\AF{-ω} which expects the first argument to be non-zero.
\begin{mathpar}
\codeblock{\begin{code}
data ℂ : Set where
  _+_i : (re im : ℝ) → ℂ
\end{code}
}
\and
\codeblock{\begin{code}
ιᶜ : ℕ → ℂ
ιᶜ n = ι n + 𝟘 i 
\end{code}
}
\and
\codeblock{\begin{code}
𝟘ᶜ = ιᶜ 0
𝟙ᶜ = ιᶜ 1
\end{code}
}
\and
\codeblock{\begin{code}
_+ᶜ_ : ℂ → ℂ → ℂ
(a + b i) +ᶜ (c + d i) = (a + c) + (b + d) i
\end{code}
}
\and
\codeblock{\begin{code}
-ᶜ_ : ℂ → ℂ
-ᶜ (x + y i) = (- x) + (- y) i
\end{code}
}
\and
\codeblock{\begin{code}
_*ᶜ_ : ℂ → ℂ → ℂ
(a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d + b * c) i
\end{code}
}
\and
\codeblock{\begin{code}
e^i_ : ℝ → ℂ
e^i_ x = (cos x) + (sin x) i
\end{code}
}
\and
\codeblock{\begin{code}
-ωᶜ : ℕ → ℕ → ℂ
-ωᶜ n k = e^i (- ι 2 * π * ι k / n)
\end{code}
}
\end{mathpar}

The aim now is to demonstrate that the twelve theorems---eight concerning ring
properties and four concerning roots‑of‑unity properties---introduced at the
beginning of this section hold for \AF{ℂ} under the operations defined above. We
translate the preceding definitions, together with the properties of the real
and natural numbers, into \vampire and apply the prover to each goal. Detailed
specifications are provided in the supplementary material located in the
subdirectory \texttt{complex}. Here we simply note that all twelve theorems were proved
automatically in a fraction of a second---an outcome that is both gratifying and
somewhat surprising, given that some of the generated proofs comprise roughly
three hundred lines of code. We regard this result as compelling evidence that
the proposed approach is practical.

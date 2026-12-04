\begin{code}[hide]
{-# OPTIONS --allow-exec #-}
--module papers.TYPES26.running-example where

open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕₚ
import Algebra.Definitions as AD
open import Vampire

infixl 6 _+ⁿ_
infixl 7 _*ⁿ_
_+ⁿ_ = ℕ._+_
_*ⁿ_ = ℕ._*_
\end{code}

\section{\label{sec:running}Case Study}

We now show our integration at work on a realistic problem, chosen for
the following reasons.
\begin{description}
  \item[Practical relevance.] It arose during one of our own
    formalisation projects.
  \item[Non-triviality.] Agda's built-in proof search could discharge
    none of the goals, and a seasoned Agda developer needed roughly two days
    to complete the proofs.\footnote{See \texttt{ICplx.agda} in the
    repository.}
  \item[Structure amenable to automation.] The difficulty lies primarily
    in mechanically assembling the constituent lemmas, whereas the
    underlying mathematical insight is comparatively straightforward.  The
    aim is therefore not to discover novel proof structure, but to automate
    the tedious discharge of goals.
\end{description}
When formalising Fast Fourier Transform (FFT) algorithms and proving their
correctness, we generalise the algorithm from the complex numbers to any
commutative ring equipped with roots of unity.  As a sanity check, we
must verify that our chosen axioms hold for the familiar case of the complex
numbers and their roots of unity.  To this end, we axiomatise the reals
together with elementary trigonometry, construct the complex numbers as
pairs of reals, define roots of unity via complex exponentiation, and use
\vampire to prove that this construction satisfies the axioms.

\paragraph*{The interface}
The axioms are the fields of a record: a carrier \AR{ℂ} with addition,
negation, multiplication, constants \AR{𝟘ᶜ} and \AR{𝟙ᶜ}, roots of unity
\AR{-ωᶜ}, and the left-hand laws of a commutative ring (the right-hand ones
follow), stated with the names of the standard library (\cref{sec:agda-to-vampire}); for instance,
\AF{LeftInverse}~\AR{𝟘ᶜ}~\AR{-ᶜ\_}~\AR{\_+ᶜ\_} unfolds to
$\forall~a \to (\AR{-ᶜ}~a)~\AR{+ᶜ}~a \equiv \AR{𝟘ᶜ}$:
\begin{mathpar}
\codeblock{\begin{code}
record Complex : Set₁ where
  field
    ℂ          : Set
    𝟘ᶜ 𝟙ᶜ      : ℂ
    _+ᶜ_ _*ᶜ_  : ℂ → ℂ → ℂ
    -ᶜ_        : ℂ → ℂ
    -ωᶜ        : ℕ → ℕ → ℂ
\end{code}
\begin{code}[hide]
  open AD {A = ℂ} _≡_
  field
\end{code}
}
\and
\codeblock{\begin{code}
    +ᶜ-assoc  : Associative _+ᶜ_
    +ᶜ-comm   : Commutative _+ᶜ_
    +ᶜ-idl    : LeftIdentity 𝟘ᶜ _+ᶜ_
    +ᶜ-inv    : LeftInverse 𝟘ᶜ -ᶜ_ _+ᶜ_
    *ᶜ-assoc  : Associative _*ᶜ_
    *ᶜ-comm   : Commutative _*ᶜ_
    *ᶜ-idl    : LeftIdentity 𝟙ᶜ _*ᶜ_
    *ᶜ-distl  : _*ᶜ_ DistributesOverˡ _+ᶜ_
\end{code}
}
\end{mathpar}
As there are no $0$-th roots of unity, \AR{-ωᶜ}~\AB{n}~\AB{k} stands for
the $k$-th power of a primitive $(1 + n)$-th root of unity, morally
$e^{-2\pi i k/(1 + n)}$, although any ring with roots of unity satisfying
the laws will do.  Writing $\zeta^{k/n}$ for the $k$-th power of the
primitive $n$-th root, the laws that we need are
$$
  \zeta^{0/x} = 1\qquad
  \zeta^{yx/x} = 1\qquad
  \zeta^{xk/xy} = \zeta^{k/y}\qquad
  \zeta^{(y + z)/x} = \zeta^{y/x}\zeta^{z/x}
$$
which, with each denominator $x$ shifted to $1 + x$, become the remaining
fields of the record:
\begin{code}
    ωᶜ-x-0    : ∀ x → -ωᶜ x 0 ≡ 𝟙ᶜ
    ωᶜ-x-yx   : ∀ x y → -ωᶜ x ((1 +ⁿ x) *ⁿ y) ≡ 𝟙ᶜ
    ωᶜ-xy-xk  : ∀ x y k → -ωᶜ (x +ⁿ y +ⁿ x *ⁿ y) ((1 +ⁿ x) *ⁿ k) ≡ -ωᶜ y k
    ωᶜ-x-y+z  : ∀ x y z → -ωᶜ x (y +ⁿ z) ≡ -ωᶜ x y *ᶜ -ωᶜ x z
\end{code}
\begin{code}[hide]
  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_
\end{code}
In the third law, $x + y + xy$ encodes the denominator $xy$, as
$(1 + x)(1 + y) = 1 + (x + y + xy)$.

\paragraph*{The reals}
The reals are a record \AD{Reals} too; below, we show its fields compactly,
grouped by kind and without the record header.  Besides the operations of
a commutative ring, with \AR{ι}~0 and \AR{ι}~1 as zero and one, there are
an embedding \AR{ι} of the naturals, an operation \AR{inv}, where
$\AR{inv}~n$ stands for $1/(1 + n)$, the constant $\pi$, and sine and
cosine.  Again, only the left-hand ring laws are axioms, and a few
trigonometric identities suffice for complex exponentiation:
\begin{code}[hide]
record Reals : Set₁ where
  infixl 6 _+_
  infixl 7 _*_
  infix 8 -_
  field
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
    ℝ           : Set
    π           : ℝ
    _+_ _*_     : ℝ → ℝ → ℝ
    -_ sin cos  : ℝ → ℝ
    ι inv       : ℕ → ℝ
\end{code}
}
\and
\codeblock{\begin{code}
    ι-inj    : ∀ m n → ι m ≡ ι n → m ≡ n
    ι-+      : ∀ m n → ι (m +ⁿ n) ≡ ι m + ι n
    ι-*      : ∀ m n → ι (m *ⁿ n) ≡ ι m * ι n
    inv-mul  : ∀ n → ι (suc n) * inv n ≡ ι 1
\end{code}
\begin{code}[hide]
  open AD {A = ℝ} _≡_
  field
\end{code}
}
\end{mathpar}
\begin{mathpar}
\codeblock{\begin{code}
    +-assoc  : Associative _+_
    +-comm   : Commutative _+_
    +-idl    : LeftIdentity (ι 0) _+_
    +-inv    : LeftInverse (ι 0) -_ _+_
\end{code}
}
\and
\codeblock{\begin{code}
    *-assoc  : Associative _*_
    *-comm   : Commutative _*_
    *-idl    : LeftIdentity (ι 1) _*_
    *-distl  : _*_ DistributesOverˡ _+_
\end{code}
}
\end{mathpar}
\begin{mathpar}
\codeblock{\begin{code}
    sin[-x]   : ∀ x → sin (- x) ≡ - sin x
    cos[-x]   : ∀ x → cos (- x) ≡ cos x
    sin[2πn]  : ∀ n → sin (ι 2 * π * ι n) ≡ ι 0
\end{code}
}
\and
\codeblock{\begin{code}
    cos[2πn]  : ∀ n → cos (ι 2 * π * ι n) ≡ ι 1
    sin[x+y]  : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y]  : ∀ x y → cos (x + y) ≡ cos x * cos y + - (sin x * sin y)
\end{code}
}
\end{mathpar}

\paragraph*{The construction}
The complex numbers are built in a module parametrised by the reals
\AB{R}, whose operations and laws thus become symbols and hints as in
\cref{sec:agda-to-vampire}.  A complex number is a record of its real and
imaginary parts, written \AB{a}~\AC{+}~\AB{b}~\AC{i}, with the usual
operations; roots of unity are defined by Euler's formula, where \AR{inv}
matches the convention for \AR{-ωᶜ}:
\begin{code}[hide]
module Construction (R : Reals) where
  open Reals R
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
  record ℂ : Set where
    no-eta-equality; pattern; constructor _+_i
    field re im : ℝ
\end{code}
\begin{code}[hide]
  open ℂ

  infixl 6 _+ᶜ_
  infixl 7 _*ᶜ_
  infix 8 -ᶜ_
\end{code}
}
\and
\codeblock{\begin{code}
  ιᶜ : ℕ → ℂ
  ιᶜ n = ι n + ι 0 i
\end{code}
}
\and
\codeblock{\begin{code}
  𝟘ᶜ 𝟙ᶜ : ℂ
  𝟘ᶜ = ιᶜ 0
  𝟙ᶜ = ιᶜ 1
\end{code}
}
\and
\codeblock{\begin{code}
  -ᶜ_ : ℂ → ℂ
  -ᶜ a = (- re a) + (- im a) i
\end{code}
}
\and
\codeblock{\begin{code}
  e^i_ : ℝ → ℂ
  e^i x = cos x + sin x i
\end{code}
}
\and
\codeblock{\begin{code}
  ℂ-η : ∀ a → a ≡ re a + im a i
  ℂ-η (x + y i) = refl
\end{code}
}
\and
\codeblock{\begin{code}
  _+ᶜ_ : ℂ → ℂ → ℂ
  a +ᶜ b = (re a + re b) + (im a + im b) i
\end{code}
}
\and
\codeblock{\begin{code}
  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- (ι 2 * π * ι k * inv n))
\end{code}
}
\and
\codeblock{\begin{code}
  _*ᶜ_ : ℂ → ℂ → ℂ
  a *ᶜ b = (re a * re b + - (im a * im b)) + (re a * im b + im a * re b) i
\end{code}
}
\end{mathpar}
The record \AD{ℂ} has no $\eta$-rule on purpose.  With it, Agda would
contract \AR{re}~\AB{a}~\AC{+}~\AR{im}~\AB{a}~\AC{i} to \AB{a} whenever it
normalises a goal or a hint, even in the statement of \AF{ℂ-η}, which
would become \AB{a}~\AD{≡}~\AB{a}.  The $\eta$-law, which relates a complex
number to its parts, would thus vanish from every problem, and \vampire
would get stuck on the proofs that need it.  Without the rule, $\eta$ is
the lemma \AF{ℂ-η}, proved by pattern matching and passed as a hint.

\paragraph*{Proving the laws}
It remains to fill in the record \AD{Complex}, proving each law with
\AM{by-vampire-with} in a configuration that runs the CASC portfolio
(\cref{sec:back-in-agda}).  Every ring law gets the same hints,
\AF{ℂ-laws}: \AF{ℂ-η}, the ring laws of the reals, and their right
distributivity \AF{*-distr}, which is itself proved by \vampire.  Neither
\AF{*-distr} nor \AF{ℂ-η} slows down the laws that do not need them, so
there is no need to tailor the hints to each law.  The
laws of roots of unity, \AF{ω-laws}, also get the properties of \AR{ι}, \AR{inv} and the
trigonometric functions, and four lemmas about the naturals from the
standard library: left distributivity of multiplication over addition,
commutativity and associativity of addition, and $n \cdot 1 = n$.
\begin{code}[hide]
  casc : Config
  casc = record default-config
    { vampire-args = "--mode" ∷ "casc" ∷ "--cores" ∷ "0" ∷ "-t" ∷ "60" ∷ [] }
\end{code}
\begin{code}
  laws : Hints
  laws = ℂ-η ∷ +-assoc ∷ +-comm ∷ +-idl ∷ +-inv ∷ *-assoc ∷ *-comm ∷ *-idl ∷ *-distl ∷ []

  *-distr : ∀ x y z → (y + z) * x ≡ y * x + z * x
  *-distr = by-vampire laws

  ℂ-laws : Hints
  ℂ-laws = *-distr ∷ laws

  ω-laws : Hints
  ω-laws = ι-inj ∷ ι-+ ∷ ι-* ∷ inv-mul
         ∷ sin[-x] ∷ cos[-x] ∷ sin[2πn] ∷ cos[2πn] ∷ sin[x+y] ∷ cos[x+y]
         ∷ ℕₚ.*-distribˡ-+ ∷ ℕₚ.+-comm ∷ ℕₚ.+-assoc ∷ ℕₚ.*-identityʳ ∷ ℂ-laws

  complex : Complex
  complex = record
    { ℂ = ℂ ; 𝟘ᶜ = 𝟘ᶜ ; 𝟙ᶜ = 𝟙ᶜ ; _+ᶜ_ = _+ᶜ_ ; _*ᶜ_ = _*ᶜ_ ; -ᶜ_ = -ᶜ_ ; -ωᶜ = -ωᶜ
    ; +ᶜ-assoc  = by-vampire-with casc ℂ-laws
    ; +ᶜ-comm   = by-vampire-with casc ℂ-laws
    ; +ᶜ-idl    = by-vampire-with casc ℂ-laws
    ; +ᶜ-inv    = by-vampire-with casc ℂ-laws
    ; *ᶜ-assoc  = by-vampire-with casc ℂ-laws
    ; *ᶜ-comm   = by-vampire-with casc ℂ-laws
    ; *ᶜ-idl    = by-vampire-with casc ℂ-laws
    ; *ᶜ-distl  = by-vampire-with casc ℂ-laws
    ; ωᶜ-x-0    = by-vampire-with casc ω-laws
    ; ωᶜ-x-yx   = by-vampire-with casc ω-laws
    ; ωᶜ-xy-xk  = by-vampire-with casc ω-laws
    ; ωᶜ-x-y+z  = by-vampire-with casc ω-laws
    }
\end{code}
All twelve laws are thus proved automatically.  \vampire finds each proof
in a fraction of a second, and \textsc{Isinglass} translates it in about a
tenth of a second, although the largest proofs are
over thirty kilobytes of Agda.  Checking the whole development, with the
provers, takes about 25 seconds, most of which is spent by Agda building
the problems and checking the proofs; with the proofs kept
(\cref{sec:back-in-agda}), it takes about 6 seconds.\footnote{See
\texttt{Complex.agda} and \texttt{ComplexKept.agda} in the repository.}
Compared with two days for manual proofs, this shows that the
approach is practical.

\paragraph*{Generative AI}
Why bother with all of this if a large language model (LLM) product can automatically solve the same goals with fewer restrictions?
To illustrate, we prompted the popular commercial package Claude Code to fill the twelve holes in the case study.
A reasonable degree of isolation was enforced to prevent the model ``cheating'' in various ways: see the supplementary material for details, including transcripts.
Claude opted to use Agda's tactic for rings~\cite{agda-ring} but struggled with it, eventually finishing in 394 seconds.
A second run was instructed not to use this kind of automation, completing proofs more straightforwardly in 201 seconds.

The two approaches are therefore complementary: ATPs are arguably less flexible and robust for this task than an LLM, but where they can solve a goal ATPs use considerably less time and compute.
LLMs could also profitably use an ATP to fill a hole, in a similar way to existing tool use.
We therefore contend that it is not a question of LLMs or ATPs, but the combination of \emph{both}.

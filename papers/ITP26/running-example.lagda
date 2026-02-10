\section{\label{sec:running}Running Example}
\todo[inline]{Introduce the running example}
\todo[inline]{Identify conjecture, translate conjecture, get Vampire proof, translation, beautification}


\begin{code}[hide]
--module papers.ITP26.running-example where


open import Relation.Binary.PropositionalEquality
open import Data.Nat as ℕ using (ℕ; zero; suc)
open import Data.Nat.Properties as ℕ using (suc-injective)
import Algebra.Structures as AlgebraStructures
import Algebra.Definitions as AlgebraDefinitions
open import Function using (_∘_)

infixl 10 _⊡_
_⊡_ = trans

\end{code}


Our running example originates from work on the formalisation of Fast Fourier
Transform (FFT) algorithms and the proof of their correctness.  Although the
classical presentation of the FFT employs complex numbers---as originally
introduced by Fourier---the algorithm is in fact generic with respect to the
underlying field: any algebraic structure possessing roots of unity that
satisfy suitable properties may be used.  Consequently, we first introduce the
notion of a commutative ring with roots of unity and enumerate the requisite
properties.  We then axiomatise the real numbers and elementary trigonometry,
and represent complex numbers as pairs of reals.  The most challenging
aspect---where our system proves particularly valuable---is demonstrating that this
representation of complex numbers satisfies all the stipulated properties.
\begin{code}
record Complex : Set₁ where
  field
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
    ℂ    : Set
    _+_  : ℂ → ℂ → ℂ
    -_   : ℂ → ℂ
    _*_  : ℂ → ℂ → ℂ
    𝟘    : ℂ
    𝟙    : ℂ

    -- exp (-i2πk / (1 + n))
    -ω   : (n : ℕ) → (k : ℕ) → ℂ
\end{code}
\begin{code}[hide]
  infix  8 -_
  infixl 7 _*_
  infixl 6 _+_
  open AlgebraDefinitions {A = ℂ} _≡_
  
  field
\end{code}
}
\and
\codeblock{\begin{code}
    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity 𝟘 _+_
    +-inv : LeftInverse 𝟘 -_ _+_

    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

    *-+-dist : _*_ DistributesOverˡ _+_
\end{code}
}
\and
\codeblock{\begin{code}
    ω-n-0  : ∀ {n}   → -ω n 0 ≡ 𝟙
    ω-n-mn : ∀ {n m} → -ω n ((1 ℕ.+ n) ℕ.* m) ≡ 𝟙
    ω-xy-xk : ∀ {x y k} → -ω (x ℕ.+ y ℕ.+ (x ℕ.* y)) ((1 ℕ.+ x) ℕ.* k) ≡ -ω y k 
    ω-n-x+y : ∀ {n x y} → -ω n (x ℕ.+ y) ≡ -ω n x * -ω n y
\end{code}
}
\end{mathpar}

\todo[inline]{Explain why $\omega$ equalities are so weird.}
We now introduce an axiomatic description of the real numbers.
\begin{code}
record Real : Set₁ where
  field
\end{code}
\begin{mathpar}
\codeblock{\begin{code}
    ℝ      : Set
    π      : ℝ
    _+_    : ℝ → ℝ → ℝ
    _*_    : ℝ → ℝ → ℝ
    fromℕ  : ℕ → ℝ
    -_     : ℝ → ℝ
    inv    : (x : ℕ) → ℝ
\end{code}
\begin{code}[hide]
  infixl 6 _-_
  infixl 6 _+_
  infixl 6 -_
  infixl 10 _*_
  infixl 10 _/_
  open AlgebraDefinitions {A = ℝ} _≡_

\end{code}
}
\and
\codeblock{\begin{code}
  -- derived operations
  _-_ : ℝ → ℝ → ℝ
  a - b = a + (- b)
  
  𝟘 = fromℕ 0
  𝟙 = fromℕ 1
  
  _/_ : ℝ → ℕ → ℝ
  a / n = a * inv n
\end{code}
\begin{code}[hide]
  field
\end{code}
}
\and
\codeblock{\begin{code}
    +-assoc : Associative _+_
    +-comm : Commutative _+_
    +-idl : LeftIdentity 𝟘 _+_
    +-invl : LeftInverse 𝟘 -_ _+_

    *-assoc : Associative _*_
    *-comm : Commutative _*_
    *-idl : LeftIdentity 𝟙 _*_

    *-+-distl : 
      _*_ DistributesOverˡ _+_
\end{code}
}
\end{mathpar}
\begin{mathpar}
\codeblock{\begin{code}
    -- 1 / (1 + x)
    inv-mull : ∀ x → fromℕ (suc x) * inv x  ≡ 𝟙
    fromℕ-inj : ∀ x y → fromℕ x ≡ fromℕ y → x ≡ y
    fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≡ fromℕ m + fromℕ n
    fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≡ fromℕ m * fromℕ n
\end{code}
\begin{code}[hide]
  field
\end{code}
}
\and
\codeblock{\begin{code}
    sin : ℝ → ℝ
    cos : ℝ → ℝ
    sin[-x] : ∀ x → sin (- x) ≡ - sin x
    cos[-x] : ∀ x → cos (- x) ≡   cos x
    sin[2πn] : ∀ n → sin (fromℕ 2 * π * fromℕ n) ≡ 𝟘
    cos[2πn] : ∀ n → cos (fromℕ 2 * π * fromℕ n) ≡ 𝟙
    sin[x+y] : ∀ x y → sin (x + y) ≡ sin x * cos y + cos x * sin y
    cos[x+y] : ∀ x y → cos (x + y) ≡ cos x * cos y - sin x * sin y
\end{code}
}
\end{mathpar}

Finally, we implement the \AM{Complex} interface using a pair of
reals, and we obtain the required root of unity via the standard trigonometric
functions.  The aim is to prove that the implementation below satisfies the
theory presented earlier.

\begin{code}
module IComplex (r : Real) where
  open Real r

  data ℂ : Set where
    _+_i : (re im : ℝ) → ℂ

  fromℕᶜ : ℕ → ℂ
  fromℕᶜ n = fromℕ n + 𝟘 i 

  𝟘ᶜ = fromℕᶜ 0
  𝟙ᶜ = fromℕᶜ 1

  _+ᶜ_ : ℂ → ℂ → ℂ
  (a + b i) +ᶜ (c + d i) = (a + c) + (b + d) i

  -ᶜ_ : ℂ → ℂ
  -ᶜ (x + y i) = (- x) + (- y) i

  _*ᶜ_ : ℂ → ℂ → ℂ
  (a + b i) *ᶜ (c + d i) = (a * c - b * d) + (a * d + b * c) i

  e^i_ : ℝ → ℂ
  e^i_ x = (cos x) + (sin x) i

  -ωᶜ : ℕ → ℕ → ℂ
  -ωᶜ n k = e^i (- fromℕ 2 * π * fromℕ k / n)
\end{code}

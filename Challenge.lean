/-
Copyright 2025-2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Verbatim upstream challenge theorem statements from `google-deepmind/formal-conjectures`
commit `5f2098d5aa4410777edbbc2d49b5b8671eec7835`:
  - `FormalConjectures/HilbertProblems/17.lean`
  - `FormalConjectures/Mathoverflow/10799.lean`
-/
module


public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

section UpstreamDefsInlined

namespace Hilbert17

open Real MvPolynomial

/--
The statement is false in general if we restrict to polynomials. The polynomial (by Motzkin)
$f(x, y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1$ takes only nonnegative values but cannot be
written as a sum of squares of polynomials.
-/
noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

end Hilbert17

namespace Mathoverflow10799

open Finset Real

/--
For $S \subseteq \{0, \ldots, n-1\}$, its $p$-biased probability is $p^{|S|} (1-p)^{n - |S|}$.
-/
noncomputable def μ {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : ℝ :=
  p ^ #S * (1 - p) ^ (n - #S)

/--
The $p$-biased measure of a family $\mathcal F \subseteq 2^{[n]}$,
i.e. $\mu_p(\mathcal F) = \sum_{S \in \mathcal F} \mu_p(S)$.
-/
noncomputable def μFamily {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ F, μ p S

/--
Given a family $F$, for a subset $S$ of $X$, `boundaryCount n F S` is the number of coordinates
$i$ such that flipping $i$ moves between $F$ and its complement.
-/
def boundaryCount (n : ℕ) (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ Xor (S ∈ F) (symmDiff S {i} ∈ F)).card

/--
The edge-boundary of $F$ is the expectation of `boundaryCount` according to $\mu_p$ over all
subsets $S$ of $X$.
-/
noncomputable def edgeBoundary (n : ℕ) (p : ℝ) (F : Finset (Finset (Fin n))) : ℝ :=
  ∑ S : Finset (Fin n), μ p S * boundaryCount n F S

/--
A family $F$ of subsets of $2^X$ is monotone increasing if it is upward closed under $\subseteq$.
-/
abbrev IsMonotoneIncreasing {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  IsUpperSet (↑F : Set (Finset (Fin n)))

/--
Following Kahn–Kalai, a family is $(C \log(1/p), p)$-optimal if the discrete isoperimetric
inequality is sharp up to the multiplicative factor $C \log(1/p)$.
-/
noncomputable def IsOptimalWith {n : ℕ} (C p : ℝ) (F : Finset (Finset (Fin n))) : Prop :=
  let m := μFamily p F
  edgeBoundary n p F ≤ C * Real.log (1 / p) * (m * Real.logb p m / p)

end Mathoverflow10799

end UpstreamDefsInlined

namespace Hilbert17

open Real MvPolynomial

/-- The Motzkin polynomial cannot be written as a sum of squares of polynomials. -/
theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  sorry

end Hilbert17

namespace Mathoverflow10799

open Finset Real

/--
The $p$-biased discrete isoperimetric inequality:
$I^p(F) \ge \frac{1}{p} \mu_p(F) \log_p \mu_p(F)$
for monotone increasing families $F$ and $0 < p < 1$.
-/
theorem discrete_isoperimetric_inequality (n : ℕ) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (F : Finset (Finset (Fin n))) (hF : IsMonotoneIncreasing F) :
    let m := μFamily p F
    edgeBoundary n p F ≥ m * Real.logb p m / p := by
  sorry

/--
Weaker version proven by Kahn–Kalai (2006): for every fixed $\varepsilon > 0$ there is a constant
$C = C_\varepsilon$ such that for every monotone increasing family $F$ with critical probability
$t$, i.e. $\mu_t(F) = 1/2$, there is some $p \in [n^{-\varepsilon} t, t]$ for which $F$ is
$(C \log(1/p), p)$-optimal.
-/
theorem mathoverflow_10799.variants.weak_kahn_kalai :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (_ : 2 ≤ n)
    (F : Finset (Finset (Fin n))) (_ : IsMonotoneIncreasing F)
    (t : ℝ) (_ : 0 < t) (_ : t < 1) (_ : μFamily t F = 1 / 2),
    ∃ p, (n : ℝ) ^ (-ε) * t ≤ p ∧ p ≤ t ∧ IsOptimalWith C p F := by
  sorry

end Mathoverflow10799

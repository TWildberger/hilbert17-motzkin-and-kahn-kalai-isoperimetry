/-
Copyright 2025-2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Verbatim upstream challenge theorem statements from `google-deepmind/formal-conjectures`
commit `5f2098d5aa4410777edbbc2d49b5b8671eec7835`:
  - `FormalConjectures/HilbertProblems/17.lean`
  - `FormalConjectures/Mathoverflow/10799.lean`
-/
module

public import UpstreamDefs

@[expose] public section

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

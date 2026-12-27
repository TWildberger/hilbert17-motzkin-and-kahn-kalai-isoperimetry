# Motzkin's Non-SOS Polynomial (Hilbert 17) and p-Biased Discrete Isoperimetry & Weak Kahn-Kalai Optimality

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Stock-`Mathlib` **Lean `v4.36.0`** formalization resolving three uncontested theorems across `FormalConjectures/HilbertProblems/17.lean` and `FormalConjectures/Mathoverflow/10799.lean` (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. `Hilbert17.f_not_sum_of_squares` (Motzkin 1967)
2. `Mathoverflow10799.discrete_isoperimetric_inequality` ($p$-biased Hamming-cube edge isoperimetry)
3. `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai` (Kahn & Kalai 2006)

## Build & Fresh Kernel Verification

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```

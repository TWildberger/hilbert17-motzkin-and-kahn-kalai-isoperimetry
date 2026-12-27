/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Compile-time standard-axiom audit for `Solution.lean`.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Hilbert17.f_not_sum_of_squares,
    ``Mathoverflow10799.discrete_isoperimetric_inequality,
    ``Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"

#check Hilbert17.f_not_sum_of_squares
#check Mathoverflow10799.discrete_isoperimetric_inequality
#check Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai
#print axioms Hilbert17.f_not_sum_of_squares
#print axioms Mathoverflow10799.discrete_isoperimetric_inequality
#print axioms Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai

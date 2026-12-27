/-
Copyright 2025-2026 The Formal Conjectures Authors & Tyler Wildberger.
Licensed under the Apache License, Version 2.0.

Complete, kernel-verified proofs over stock Mathlib `v4.36.0` for:
  1. `Hilbert17.f_not_sum_of_squares` (`FormalConjectures/HilbertProblems/17.lean`)
  2. `Mathoverflow10799.discrete_isoperimetric_inequality` (`FormalConjectures/Mathoverflow/10799.lean`)
  3. `Mathoverflow10799.mathoverflow_10799.variants.weak_kahn_kalai` (`FormalConjectures/Mathoverflow/10799.lean`)
-/
module

public import UpstreamDefs
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! ## Part 1: Private Helpers for Motzkin's Non-SOS Theorem (`Hilbert17`) -/

namespace Hilbert17

open Real MvPolynomial

private noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma mon_zero (a b : ℕ) : mon a b 0 = a := by
  simp [mon]

private lemma mon_one (a b : ℕ) : mon a b 1 = b := by
  simp [mon]

private lemma fin2_finsupp_ext {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) :
    m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma mon_add (a₁ b₁ a₂ b₂ : ℕ) :
    mon a₁ b₁ + mon a₂ b₂ = mon (a₁ + a₂) (b₁ + b₂) := by
  apply fin2_finsupp_ext <;> simp [mon]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (∑ i ∈ s, g i).coeff m = ∑ i ∈ s, (g i).coeff m := by
  simp

private lemma X0_pow_mul_X1_pow (a b : ℕ) :
    (X 0 : MvPolynomial (Fin 2) ℝ) ^ a * X 1 ^ b = MvPolynomial.monomial (mon a b) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]
  rfl

private lemma f_eq_monomials :
    f = MvPolynomial.monomial (mon 4 2) 1 + MvPolynomial.monomial (mon 2 4) 1 +
      MvPolynomial.monomial (mon 2 2) (-3) + MvPolynomial.monomial (mon 0 0) 1 := by
  unfold f
  have h3 : -(3 : MvPolynomial (Fin 2) ℝ) * (X 0 ^ 2 * X 1 ^ 2) =
      MvPolynomial.monomial (mon 2 2) (-3) := by
    have hc : (-3 : MvPolynomial (Fin 2) ℝ) = C (-3 : ℝ) := by
      rw [map_neg, map_ofNat]
    rw [X0_pow_mul_X1_pow, hc, MvPolynomial.C_mul_monomial, mul_one]
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.monomial (mon 0 0) 1 := by
    have hz : mon 0 0 = 0 := by apply fin2_finsupp_ext <;> simp [mon]
    rw [hz]
    rfl
  rw [sub_eq_add_neg, show -(3 * X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
      -(3 : MvPolynomial (Fin 2) ℝ) * (X 0 ^ 2 * X 1 ^ 2) from by ring,
    X0_pow_mul_X1_pow 4 2, X0_pow_mul_X1_pow 2 4, h3, h1]

private lemma f_coeff_zero_of_ne (m : Fin 2 →₀ ℕ)
    (h42 : ¬(m 0 = 4 ∧ m 1 = 2))
    (h24 : ¬(m 0 = 2 ∧ m 1 = 4))
    (h22 : ¬(m 0 = 2 ∧ m 1 = 2))
    (h00 : ¬(m 0 = 0 ∧ m 1 = 0)) :
    f.coeff m = 0 := by
  have ne_mon : ∀ a b, ¬(m 0 = a ∧ m 1 = b) → mon a b ≠ m := by
    intro a b hab h
    apply hab
    exact ⟨by simpa [mon] using (congrArg (fun x => x 0) h).symm,
           by simpa [mon] using (congrArg (fun x => x 1) h).symm⟩
  have h1a := ne_mon 4 2 h42
  have h2a := ne_mon 2 4 h24
  have h3a := ne_mon 2 2 h22
  have h4a := ne_mon 0 0 h00
  simp [f_eq_monomials, MvPolynomial.coeff_monomial, h1a, h2a, h3a, h4a]

private lemma f_coeff_two_two : f.coeff (mon 2 2) = -3 := by
  have h42a : mon 4 2 ≠ mon 2 2 := fun h => by
    have := congrArg (fun x => x 0) h; simp [mon] at this
  have h24a : mon 2 4 ≠ mon 2 2 := fun h => by
    have := congrArg (fun x => x 1) h; simp [mon] at this
  have h00a : mon 0 0 ≠ mon 2 2 := fun h => by
    have := congrArg (fun x => x 0) h; simp [mon] at this
  simp [f_eq_monomials, MvPolynomial.coeff_monomial, h42a, h24a, h00a]

private lemma coeff_sq_eq_sq_of_unique (p : MvPolynomial (Fin 2) ℝ) (m₀ : Fin 2 →₀ ℕ)
    (huniq : ∀ m₁ m₂ : Fin 2 →₀ ℕ, m₁ + m₂ = m₀ + m₀ →
      p.coeff m₁ ≠ 0 → p.coeff m₂ ≠ 0 → m₁ = m₀) :
    (p ^ 2).coeff (m₀ + m₀) = (p.coeff m₀) ^ 2 := by
  rw [sq p, MvPolynomial.coeff_mul]
  rw [Finset.sum_eq_single (m₀, m₀)]
  · ring
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_contra hmul
    rcases mul_ne_zero_iff.mp hmul with ⟨hc1, hc2⟩
    have hm1 : x.1 = m₀ := huniq x.1 x.2 hx hc1 hc2
    have hm2 : x.2 = m₀ := add_left_cancel (hm1 ▸ hx)
    exact hne (Prod.ext hm1 hm2)
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

private lemma all_coeff_zero_of_unique {n : ℕ} (S : Fin n → MvPolynomial (Fin 2) ℝ)
    (hf : f = ∑ i, S i ^ 2) (m₀ : Fin 2 →₀ ℕ) (hfc : f.coeff (m₀ + m₀) = 0)
    (huniq : ∀ (i : Fin n) (m₁ m₂ : Fin 2 →₀ ℕ), m₁ + m₂ = m₀ + m₀ →
      (S i).coeff m₁ ≠ 0 → (S i).coeff m₂ ≠ 0 → m₁ = m₀) :
    ∀ i : Fin n, (S i).coeff m₀ = 0 := by
  have hsum : ∑ i : Fin n, ((S i).coeff m₀) ^ 2 = 0 := by
    calc
      ∑ i : Fin n, ((S i).coeff m₀) ^ 2
          = ∑ i : Fin n, ((S i) ^ 2).coeff (m₀ + m₀) :=
        Finset.sum_congr rfl fun i _ => (coeff_sq_eq_sq_of_unique (S i) m₀ (huniq i)).symm
      _ = (∑ i : Fin n, (S i) ^ 2).coeff (m₀ + m₀) := (coeff_finset_sum _ _ _).symm
      _ = f.coeff (m₀ + m₀) := by rw [← hf]
      _ = 0 := hfc
  intro i
  have hsq : ((S i).coeff m₀) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((S j).coeff m₀))).mp hsum i
      (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

private lemma lex_encode_eq {B a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ ≤ B) (hb₂ : b₂ ≤ B)
    (heq : a₁ * (B + 1) + b₁ = a₂ * (B + 1) + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (a₁ + 1) * (B + 1) ≤ a₂ * (B + 1) := Nat.mul_le_mul_right (B + 1) hlt
      nlinarith
    · have h1 : (a₂ + 1) * (B + 1) ≤ a₁ * (B + 1) := Nat.mul_le_mul_right (B + 1) hgt
      nlinarith
  subst ha
  exact ⟨rfl, by omega⟩

private theorem motzkin_not_sos_core :
    ¬∃ (n : ℕ) (_ : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  classical
  rintro ⟨n, _, S, hf⟩
  let U : Finset (Fin 2 →₀ ℕ) := Finset.univ.biUnion fun i => (S i).support
  have mem_U : ∀ {i : Fin n} {m : Fin 2 →₀ ℕ}, (S i).coeff m ≠ 0 → m ∈ U := by
    intro i m hm
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, MvPolynomial.mem_support_iff.mpr hm⟩
  -- Step 1a: Every nonzero monomial in `S i` has `m 0 ≤ 2`.
  have hdeg0 : ∀ m ∈ U, m 0 ≤ 2 := by
    intro m_in hm_in
    by_contra hgt
    have hge3 : 3 ≤ m_in 0 := by omega
    let B : ℕ := U.sup fun m => m 1
    have hleB : ∀ m ∈ U, m 1 ≤ B := fun m hm => Finset.le_sup (f := fun m => m 1) hm
    let key : (Fin 2 →₀ ℕ) → ℕ := fun m => m 0 * (B + 1) + m 1
    obtain ⟨m₀, hm₀U, hmax⟩ := Finset.exists_max_image U key ⟨m_in, hm_in⟩
    have hm₀_ge3 : 3 ≤ m₀ 0 := by
      have hk : key m_in ≤ key m₀ := hmax m_in hm_in
      have hb₀ : m₀ 1 ≤ B := hleB m₀ hm₀U
      dsimp [key] at hk
      by_contra hlt3
      have hle2 : m₀ 0 ≤ 2 := by omega
      nlinarith
    have hfc : f.coeff (m₀ + m₀) = 0 := by
      apply f_coeff_zero_of_ne <;> simp <;> omega
    have hall0 : ∀ i : Fin n, (S i).coeff m₀ = 0 := by
      apply all_coeff_zero_of_unique S hf m₀ hfc
      intro i m₁ m₂ hsum hc1 hc2
      have hm₁U : m₁ ∈ U := mem_U hc1
      have hm₂U : m₂ ∈ U := mem_U hc2
      have hk₁ : key m₁ ≤ key m₀ := hmax m₁ hm₁U
      have hk₂ : key m₂ ≤ key m₀ := hmax m₂ hm₂U
      have hksum : key m₁ + key m₂ = 2 * key m₀ := by
        have h0 : m₁ 0 + m₂ 0 = m₀ 0 + m₀ 0 := by simpa using congrArg (fun x => x 0) hsum
        have h1 : m₁ 1 + m₂ 1 = m₀ 1 + m₀ 1 := by simpa using congrArg (fun x => x 1) hsum
        dsimp [key]
        nlinarith
      have hkeq : key m₁ = key m₀ := by omega
      rcases lex_encode_eq (hleB m₁ hm₁U) (hleB m₀ hm₀U) hkeq with ⟨he0, he1⟩
      exact fin2_finsupp_ext he0 he1
    rcases Finset.mem_biUnion.mp hm₀U with ⟨i₀, _, hi₀⟩
    exact (MvPolynomial.mem_support_iff.mp hi₀) (hall0 i₀)
  -- Step 1b: Every nonzero monomial in `S i` has `m 1 ≤ 2`.
  have hdeg1 : ∀ m ∈ U, m 1 ≤ 2 := by
    intro m_in hm_in
    by_contra hgt
    have hge3 : 3 ≤ m_in 1 := by omega
    let A : ℕ := U.sup fun m => m 0
    have hleA : ∀ m ∈ U, m 0 ≤ A := fun m hm => Finset.le_sup (f := fun m => m 0) hm
    let key : (Fin 2 →₀ ℕ) → ℕ := fun m => m 1 * (A + 1) + m 0
    obtain ⟨m₀, hm₀U, hmax⟩ := Finset.exists_max_image U key ⟨m_in, hm_in⟩
    have hm₀_ge3 : 3 ≤ m₀ 1 := by
      have hk : key m_in ≤ key m₀ := hmax m_in hm_in
      have ha₀ : m₀ 0 ≤ A := hleA m₀ hm₀U
      dsimp [key] at hk
      by_contra hlt3
      have hle2 : m₀ 1 ≤ 2 := by omega
      nlinarith
    have hfc : f.coeff (m₀ + m₀) = 0 := by
      apply f_coeff_zero_of_ne <;> simp <;> omega
    have hall0 : ∀ i : Fin n, (S i).coeff m₀ = 0 := by
      apply all_coeff_zero_of_unique S hf m₀ hfc
      intro i m₁ m₂ hsum hc1 hc2
      have hm₁U : m₁ ∈ U := mem_U hc1
      have hm₂U : m₂ ∈ U := mem_U hc2
      have hk₁ : key m₁ ≤ key m₀ := hmax m₁ hm₁U
      have hk₂ : key m₂ ≤ key m₀ := hmax m₂ hm₂U
      have hksum : key m₁ + key m₂ = 2 * key m₀ := by
        have h0 : m₁ 0 + m₂ 0 = m₀ 0 + m₀ 0 := by simpa using congrArg (fun x => x 0) hsum
        have h1 : m₁ 1 + m₂ 1 = m₀ 1 + m₀ 1 := by simpa using congrArg (fun x => x 1) hsum
        dsimp [key]
        nlinarith
      have hkeq : key m₁ = key m₀ := by omega
      rcases lex_encode_eq (hleA m₁ hm₁U) (hleA m₀ hm₀U) hkeq with ⟨he1, he0⟩
      exact fin2_finsupp_ext he0 he1
    rcases Finset.mem_biUnion.mp hm₀U with ⟨i₀, _, hi₀⟩
    exact (MvPolynomial.mem_support_iff.mp hi₀) (hall0 i₀)
  -- Step 2: `(S i).coeff (mon 2 2) = 0`.
  have hc22 : ∀ i : Fin n, (S i).coeff (mon 2 2) = 0 := by
    apply all_coeff_zero_of_unique S hf (mon 2 2)
    · rw [mon_add]; apply f_coeff_zero_of_ne <;> simp [mon_zero, mon_one]
    · intro i m₁ m₂ hsum hc1 hc2
      have h0 : m₁ 0 + m₂ 0 = 4 := by simpa [mon] using congrArg (fun x => x 0) hsum
      have h1 : m₁ 1 + m₂ 1 = 4 := by simpa [mon] using congrArg (fun x => x 1) hsum
      have b10 := hdeg0 m₁ (mem_U hc1)
      have b20 := hdeg0 m₂ (mem_U hc2)
      have b11 := hdeg1 m₁ (mem_U hc1)
      have b21 := hdeg1 m₂ (mem_U hc2)
      apply fin2_finsupp_ext <;> simp [mon] <;> omega
  -- Step 3a: `(S i).coeff (mon 2 0) = 0`.
  have hc20 : ∀ i : Fin n, (S i).coeff (mon 2 0) = 0 := by
    apply all_coeff_zero_of_unique S hf (mon 2 0)
    · rw [mon_add]; apply f_coeff_zero_of_ne <;> simp [mon_zero, mon_one]
    · intro i m₁ m₂ hsum hc1 hc2
      have h0 : m₁ 0 + m₂ 0 = 4 := by simpa [mon] using congrArg (fun x => x 0) hsum
      have h1 : m₁ 1 + m₂ 1 = 0 := by simpa [mon] using congrArg (fun x => x 1) hsum
      have b10 := hdeg0 m₁ (mem_U hc1)
      have b20 := hdeg0 m₂ (mem_U hc2)
      apply fin2_finsupp_ext <;> simp [mon] <;> omega
  -- Step 3b: `(S i).coeff (mon 0 2) = 0`.
  have hc02 : ∀ i : Fin n, (S i).coeff (mon 0 2) = 0 := by
    apply all_coeff_zero_of_unique S hf (mon 0 2)
    · rw [mon_add]; apply f_coeff_zero_of_ne <;> simp [mon_zero, mon_one]
    · intro i m₁ m₂ hsum hc1 hc2
      have h0 : m₁ 0 + m₂ 0 = 0 := by simpa [mon] using congrArg (fun x => x 0) hsum
      have h1 : m₁ 1 + m₂ 1 = 4 := by simpa [mon] using congrArg (fun x => x 1) hsum
      have b11 := hdeg1 m₁ (mem_U hc1)
      have b21 := hdeg1 m₂ (mem_U hc2)
      apply fin2_finsupp_ext <;> simp [mon] <;> omega
  -- Step 4a: `(S i).coeff (mon 1 0) = 0`.
  have hc10 : ∀ i : Fin n, (S i).coeff (mon 1 0) = 0 := by
    apply all_coeff_zero_of_unique S hf (mon 1 0)
    · rw [mon_add]; apply f_coeff_zero_of_ne <;> simp [mon_zero, mon_one]
    · intro i m₁ m₂ hsum hc1 hc2
      have h0 : m₁ 0 + m₂ 0 = 2 := by simpa [mon] using congrArg (fun x => x 0) hsum
      have h1 : m₁ 1 + m₂ 1 = 0 := by simpa [mon] using congrArg (fun x => x 1) hsum
      have hne1 : m₁ 0 ≠ 2 := by
        intro heq
        have hm : m₁ = mon 2 0 := by apply fin2_finsupp_ext <;> simp [mon] <;> omega
        exact hc1 (hm ▸ hc20 i)
      have hne2 : m₂ 0 ≠ 2 := by
        intro heq
        have hm : m₂ = mon 2 0 := by apply fin2_finsupp_ext <;> simp [mon] <;> omega
        exact hc2 (hm ▸ hc20 i)
      apply fin2_finsupp_ext <;> simp [mon] <;> omega
  -- Step 4b: `(S i).coeff (mon 0 1) = 0`.
  have hc01 : ∀ i : Fin n, (S i).coeff (mon 0 1) = 0 := by
    apply all_coeff_zero_of_unique S hf (mon 0 1)
    · rw [mon_add]; apply f_coeff_zero_of_ne <;> simp [mon_zero, mon_one]
    · intro i m₁ m₂ hsum hc1 hc2
      have h0 : m₁ 0 + m₂ 0 = 0 := by simpa [mon] using congrArg (fun x => x 0) hsum
      have h1 : m₁ 1 + m₂ 1 = 2 := by simpa [mon] using congrArg (fun x => x 1) hsum
      have hne1 : m₁ 1 ≠ 2 := by
        intro heq
        have hm : m₁ = mon 0 2 := by apply fin2_finsupp_ext <;> simp [mon] <;> omega
        exact hc1 (hm ▸ hc02 i)
      have hne2 : m₂ 1 ≠ 2 := by
        intro heq
        have hm : m₂ = mon 0 2 := by apply fin2_finsupp_ext <;> simp [mon] <;> omega
        exact hc2 (hm ▸ hc02 i)
      apply fin2_finsupp_ext <;> simp [mon] <;> omega
  -- Step 5: At `m₀ = mon 1 1`, `f.coeff (mon 2 2) = -3 = ∑ i, ((S i).coeff (mon 1 1))^2 ≥ 0`.
  have hsq11 : ∀ i : Fin n, ((S i) ^ 2).coeff (mon 2 2) = ((S i).coeff (mon 1 1)) ^ 2 := by
    intro i
    have h22 : mon 1 1 + mon 1 1 = mon 2 2 := mon_add 1 1 1 1
    rw [← h22]
    apply coeff_sq_eq_sq_of_unique (S i) (mon 1 1)
    intro m₁ m₂ hsum hc1 hc2
    have h0 : m₁ 0 + m₂ 0 = 2 := by simpa [mon] using congrArg (fun x => x 0) hsum
    have h1 : m₁ 1 + m₂ 1 = 2 := by simpa [mon] using congrArg (fun x => x 1) hsum
    have not_pair : ∀ (m : Fin 2 →₀ ℕ), (S i).coeff m ≠ 0 →
        ¬(m 0 = 2 ∧ m 1 = 2) ∧ ¬(m 0 = 2 ∧ m 1 = 0) ∧ ¬(m 0 = 0 ∧ m 1 = 2) ∧
        ¬(m 0 = 1 ∧ m 1 = 0) ∧ ¬(m 0 = 0 ∧ m 1 = 1) := by
      intro m hcm
      have mk_eq : ∀ a b, m 0 = a → m 1 = b → m = mon a b := fun a b ha hb => by
        apply fin2_finsupp_ext <;> simp [mon, ha, hb]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨ha, hb⟩; exact hcm (mk_eq 2 2 ha hb ▸ hc22 i)
      · rintro ⟨ha, hb⟩; exact hcm (mk_eq 2 0 ha hb ▸ hc20 i)
      · rintro ⟨ha, hb⟩; exact hcm (mk_eq 0 2 ha hb ▸ hc02 i)
      · rintro ⟨ha, hb⟩; exact hcm (mk_eq 1 0 ha hb ▸ hc10 i)
      · rintro ⟨ha, hb⟩; exact hcm (mk_eq 0 1 ha hb ▸ hc01 i)
    have np1 := not_pair m₁ hc1
    have np2 := not_pair m₂ hc2
    apply fin2_finsupp_ext <;> simp [mon] <;> omega
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin n, ((S i).coeff (mon 1 1)) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have heq_neg3 : ∑ i : Fin n, ((S i).coeff (mon 1 1)) ^ 2 = -3 := by
    calc
      ∑ i : Fin n, ((S i).coeff (mon 1 1)) ^ 2
          = ∑ i : Fin n, ((S i) ^ 2).coeff (mon 2 2) :=
        Finset.sum_congr rfl fun i _ => (hsq11 i).symm
      _ = (∑ i : Fin n, (S i) ^ 2).coeff (mon 2 2) := (coeff_finset_sum _ _ _).symm
      _ = f.coeff (mon 2 2) := by rw [← hf]
      _ = -3 := f_coeff_two_two
  linarith

end Hilbert17

/-! ## Part 2: Private Helpers for Discrete Isoperimetric & Weak Kahn–Kalai (`Mathoverflow10799`) -/

namespace Mathoverflow10799

open Finset Real

private def lift₀ {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  A.map Fin.castSuccEmb

private def lift₁ {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (A.map Fin.castSuccEmb)

private def proj {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ S

private def slice₀ {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A => lift₀ A ∈ F

private def slice₁ {n : ℕ} (F : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A => lift₁ A ∈ F

private lemma last_notMem_lift₀ {n : ℕ} (A : Finset (Fin n)) : Fin.last n ∉ lift₀ A := by
  simp [lift₀, Fin.castSucc_ne_last]

private lemma last_mem_lift₁ {n : ℕ} (A : Finset (Fin n)) : Fin.last n ∈ lift₁ A := by
  simp [lift₁]

private lemma proj_lift₀ {n : ℕ} (A : Finset (Fin n)) : proj (lift₀ A) = A := by
  ext i
  simp [proj, lift₀]

private lemma proj_lift₁ {n : ℕ} (A : Finset (Fin n)) : proj (lift₁ A) = A := by
  ext i
  simp [proj, lift₁, Fin.castSucc_ne_last]

private lemma lift₀_injective {n : ℕ} :
    Function.Injective (lift₀ : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro A B h
  simpa [proj_lift₀] using congrArg proj h

private lemma lift₁_injective {n : ℕ} :
    Function.Injective (lift₁ : Finset (Fin n) → Finset (Fin (n + 1))) := by
  intro A B h
  simpa [proj_lift₁] using congrArg proj h

private lemma lift₀_proj_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) : lift₀ (proj S) = S := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [last_notMem_lift₀, h]
  · intro i
    simp [lift₀, proj]

private lemma lift₁_proj_of_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) : lift₁ (proj S) = S := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [last_mem_lift₁, h]
  · intro i
    simp [lift₁, proj, Fin.castSucc_ne_last]

private lemma sum_finset_succ {n : ℕ} (g : Finset (Fin (n + 1)) → ℝ) :
    (∑ S : Finset (Fin (n + 1)), g S) =
      (∑ A : Finset (Fin n), g (lift₀ A)) + (∑ A : Finset (Fin n), g (lift₁ A)) := by
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Finset (Fin (n + 1)))))
      (p := fun S => Fin.last n ∈ S) (f := g)).symm
  rw [hsplit, add_comm]
  congr 1
  · have himg :
        (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∉ S) =
          (Finset.univ : Finset (Finset (Fin n))).image lift₀ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hnot
        exact ⟨proj S, lift₀_proj_of_notMem hnot⟩
      · rintro ⟨A, rfl⟩
        exact last_notMem_lift₀ A
    rw [himg, Finset.sum_image fun A _ B _ h => lift₀_injective h]
  · have himg :
        (Finset.univ.filter fun S : Finset (Fin (n + 1)) => Fin.last n ∈ S) =
          (Finset.univ : Finset (Finset (Fin n))).image lift₁ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmem
        exact ⟨proj S, lift₁_proj_of_mem hmem⟩
      · rintro ⟨A, rfl⟩
        exact last_mem_lift₁ A
    rw [himg, Finset.sum_image fun A _ B _ h => lift₁_injective h]

private lemma card_le_n {n : ℕ} (A : Finset (Fin n)) : #A ≤ n :=
  A.card_le_univ.trans_eq (Fintype.card_fin n)

private lemma mu_lift₀ {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (lift₀ A) = (1 - p) * μ p A := by
  have hA : #A ≤ n := card_le_n A
  have hc : #(lift₀ A) = #A := Finset.card_map _
  have hsub : n + 1 - #A = (n - #A) + 1 := by omega
  unfold μ
  rw [hc, hsub, pow_succ]
  ring

private lemma mu_lift₁ {n : ℕ} (p : ℝ) (A : Finset (Fin n)) :
    μ p (lift₁ A) = p * μ p A := by
  have hc : #(lift₁ A) = #A + 1 := by
    rw [show lift₁ A = insert (Fin.last n) (lift₀ A) from rfl,
      Finset.card_insert_of_notMem (last_notMem_lift₀ A), lift₀, Finset.card_map]
  have hsub : n + 1 - (#A + 1) = n - #A := by omega
  unfold μ
  rw [hc, hsub, pow_succ]
  ring

private lemma muFamily_succ {n : ℕ} (p : ℝ) (F : Finset (Finset (Fin (n + 1)))) :
    μFamily p F = (1 - p) * μFamily p (slice₀ F) + p * μFamily p (slice₁ F) := by
  have hite : ∀ {m : ℕ} (G : Finset (Finset (Fin m))),
      μFamily p G = ∑ S : Finset (Fin m), if S ∈ G then μ p S else 0 := by
    intro m G
    unfold μFamily
    rw [← Finset.sum_filter]
    congr 1
    ext S
    simp
  rw [hite F, sum_finset_succ, hite (slice₀ F), hite (slice₁ F),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : lift₀ A ∈ F <;> simp [slice₀, h, mu_lift₀]
  · refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h : lift₁ A ∈ F <;> simp [slice₁, h, mu_lift₁]

private lemma slice₀_mono {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : IsMonotoneIncreasing (slice₀ F) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, slice₀, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  have hsub : lift₀ A ≤ lift₀ B := Finset.map_subset_map.mpr hAB
  exact hF hsub hA

private lemma slice₁_mono {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : IsMonotoneIncreasing (slice₁ F) := by
  intro A B hAB hA
  simp only [Finset.mem_coe, slice₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  have hsub : lift₁ A ≤ lift₁ B := Finset.insert_subset_insert _ (Finset.map_subset_map.mpr hAB)
  exact hF hsub hA

private lemma slice₀_subset_slice₁ {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) : slice₀ F ⊆ slice₁ F := by
  intro A hA
  simp only [slice₀, slice₁, Finset.mem_filter, Finset.mem_univ, true_and] at hA ⊢
  have hsub : lift₀ A ≤ lift₁ A := Finset.subset_insert _ _
  exact hF hsub hA

private lemma symmDiff_lift₀_castSucc {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    symmDiff (lift₀ A) {i.castSucc} = lift₀ (symmDiff A {i}) := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [lift₀, Finset.mem_symmDiff, (Fin.castSucc_ne_last i).symm]
  · intro k
    simp [lift₀, Finset.mem_symmDiff]

private lemma symmDiff_lift₀_last {n : ℕ} (A : Finset (Fin n)) :
    symmDiff (lift₀ A) {Fin.last n} = lift₁ A := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [lift₀, lift₁, Finset.mem_symmDiff, Fin.castSucc_ne_last]
  · intro k
    simp [lift₀, lift₁, Finset.mem_symmDiff, Fin.castSucc_ne_last]

private lemma symmDiff_lift₁_castSucc {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    symmDiff (lift₁ A) {i.castSucc} = lift₁ (symmDiff A {i}) := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [lift₁, Finset.mem_symmDiff, (Fin.castSucc_ne_last i).symm]
  · intro k
    simp [lift₁, Finset.mem_symmDiff, Fin.castSucc_ne_last]

private lemma symmDiff_lift₁_last {n : ℕ} (A : Finset (Fin n)) :
    symmDiff (lift₁ A) {Fin.last n} = lift₀ A := by
  ext x
  refine Fin.lastCases ?_ ?_ x
  · simp [lift₀, lift₁, Finset.mem_symmDiff, Fin.castSucc_ne_last]
  · intro k
    simp [lift₀, lift₁, Finset.mem_symmDiff, Fin.castSucc_ne_last]

private lemma boundaryCount_lift₀ {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (A : Finset (Fin n)) :
    (boundaryCount (n + 1) F (lift₀ A) : ℝ) =
      (boundaryCount n (slice₀ F) A : ℝ) +
        (if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then 1 else 0) := by
  have hcard : ∀ {m : ℕ} (P : Fin m → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℝ) = ∑ j : Fin m, if P j then (1 : ℝ) else 0 := by
    intro m P _
    rw [Finset.card_filter]
    push_cast
    rfl
  unfold boundaryCount
  rw [hcard, hcard, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [symmDiff_lift₀_castSucc]
    simp [slice₀]
  · rw [symmDiff_lift₀_last]
    simp [slice₀, slice₁]

private lemma boundaryCount_lift₁ {n : ℕ} (F : Finset (Finset (Fin (n + 1))))
    (A : Finset (Fin n)) :
    (boundaryCount (n + 1) F (lift₁ A) : ℝ) =
      (boundaryCount n (slice₁ F) A : ℝ) +
        (if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then 1 else 0) := by
  have hcard : ∀ {m : ℕ} (P : Fin m → Prop) [DecidablePred P],
      ((Finset.univ.filter P).card : ℝ) = ∑ j : Fin m, if P j then (1 : ℝ) else 0 := by
    intro m P _
    rw [Finset.card_filter]
    push_cast
    rfl
  unfold boundaryCount
  rw [hcard, hcard, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [symmDiff_lift₁_castSucc]
    simp [slice₁]
  · rw [symmDiff_lift₁_last]
    have hxor : Xor (lift₁ A ∈ F) (lift₀ A ∈ F) ↔ Xor (A ∈ slice₀ F) (A ∈ slice₁ F) := by
      simp only [slice₀, slice₁, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h0 : lift₀ A ∈ F <;> by_cases h1 : lift₁ A ∈ F <;> simp [Xor, h0, h1]
    simp only [hxor]

private lemma edgeBoundary_succ {n : ℕ} (p : ℝ) {F : Finset (Finset (Fin (n + 1)))}
    (hF : IsMonotoneIncreasing F) :
    edgeBoundary (n + 1) p F =
      (1 - p) * edgeBoundary n p (slice₀ F) + p * edgeBoundary n p (slice₁ F) +
        (μFamily p (slice₁ F) - μFamily p (slice₀ F)) := by
  have hsub : slice₀ F ⊆ slice₁ F := slice₀_subset_slice₁ hF
  unfold edgeBoundary
  rw [sum_finset_succ]
  simp only [mu_lift₀, mu_lift₁, boundaryCount_lift₀, boundaryCount_lift₁]
  have hdiff :
      (∑ A : Finset (Fin n),
          μ p A * (if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then (1 : ℝ) else 0)) =
        μFamily p (slice₁ F) - μFamily p (slice₀ F) := by
    have hite : ∀ (G : Finset (Finset (Fin n))),
        μFamily p G = ∑ A : Finset (Fin n), if A ∈ G then μ p A else 0 := by
      intro G
      unfold μFamily
      rw [← Finset.sum_filter]
      congr 1; ext A; simp
    rw [hite (slice₁ F), hite (slice₀ F), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases h0 : A ∈ slice₀ F
    · have h1 : A ∈ slice₁ F := hsub h0
      simp [Xor, h0, h1]
    · by_cases h1 : A ∈ slice₁ F <;> simp [Xor, h0, h1]
  have halg :
      (∑ A : Finset (Fin n),
          (1 - p) * μ p A *
            ((boundaryCount n (slice₀ F) A : ℝ) +
              if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then 1 else 0)) +
        (∑ A : Finset (Fin n),
          p * μ p A *
            ((boundaryCount n (slice₁ F) A : ℝ) +
              if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then 1 else 0)) =
      (1 - p) * (∑ A : Finset (Fin n), μ p A * (boundaryCount n (slice₀ F) A : ℝ)) +
        p * (∑ A : Finset (Fin n), μ p A * (boundaryCount n (slice₁ F) A : ℝ)) +
        (∑ A : Finset (Fin n),
          μ p A * (if Xor (A ∈ slice₀ F) (A ∈ slice₁ F) then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    ring
  rw [halg, hdiff]

private lemma mu_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset (Fin n)) : 0 ≤ μ p S := by
  unfold μ
  have h1 : 0 ≤ 1 - p := by linarith
  positivity

private lemma muFamily_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset (Fin n))) : 0 ≤ μFamily p F :=
  Finset.sum_nonneg fun S _ => mu_nonneg hp0 hp1 S

private lemma muFamily_mono_subset {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset (Finset (Fin n))} (hFG : F ⊆ G) : μFamily p F ≤ μFamily p G :=
  Finset.sum_le_sum_of_subset_of_nonneg hFG fun S _ _ => mu_nonneg hp0 hp1 S

private lemma edgeBoundary_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (Finset (Fin n))) : 0 ≤ edgeBoundary n p F := by
  unfold edgeBoundary
  refine Finset.sum_nonneg fun S _ => ?_
  exact mul_nonneg (mu_nonneg hp0 hp1 S) (Nat.cast_nonneg _)

/-- Two-point entropy inequality underlying the discrete isoperimetric inductive step. -/
private lemma two_point_isoperimetric_step {p a b : ℝ} (hp : 0 < p) (hp' : p < 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    let m := (1 - p) * a + p * b
    m * Real.logb p m / p ≤
      ((1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p)) + (b - a) := by
  intro m
  have hLp : Real.log p < 0 := Real.log_neg hp hp'
  have hphi : 0 ≤ m * Real.log m - (1 - p) * a * Real.log a - p * b * Real.log b -
      p * Real.log p * (b - a) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rcases eq_or_lt_of_le hab with rfl | hb_pos
      · dsimp [m]; norm_num
      · have hm : m = p * b := by dsimp [m]; ring
        rw [hm, Real.log_mul hp.ne' hb_pos.ne', Real.log_zero]
        ring_nf
        exact le_rfl
    · rcases eq_or_lt_of_le hab with rfl | hab_lt
      · have hm : m = a := by dsimp [m]; ring
        rw [hm]
        ring_nf
        exact le_rfl
      · let φ : ℝ → ℝ := fun x =>
          ((1 - p) * a + p * x) * Real.log ((1 - p) * a + p * x) -
            (1 - p) * a * Real.log a - p * x * Real.log x - p * Real.log p * (x - a)
        let φ' : ℝ → ℝ := fun x =>
          p * (Real.log ((1 - p) * a + p * x) - Real.log (p * x))
        have hderiv : ∀ x, a ≤ x → HasDerivAt φ (φ' x) x := by
          intro x hx
          have hx_pos : 0 < x := lt_of_lt_of_le ha_pos hx
          have h1mp : 0 < 1 - p := by linarith
          have hmx_pos : 0 < (1 - p) * a + p * x := by positivity
          have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
          have hlin : HasDerivAt (fun y : ℝ => (1 - p) * a + p * y) p x := by
            simpa using (hid.const_mul p).const_add ((1 - p) * a)
          have hmul_log : ∀ {u : ℝ}, u ≠ 0 →
              HasDerivAt (fun z : ℝ => z * Real.log z) (Real.log u + 1) u := by
            intro u hu
            have h1 := (hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu)
            convert h1 using 1
            field_simp [hu]
          have hterm1 : HasDerivAt
              (fun y : ℝ => ((1 - p) * a + p * y) * Real.log ((1 - p) * a + p * y))
              ((Real.log ((1 - p) * a + p * x) + 1) * p) x := by
            have h := hlin.fun_mul (hlin.log hmx_pos.ne')
            convert h using 1
            field_simp [hmx_pos.ne']
          have hterm2 : HasDerivAt (fun _ : ℝ => (1 - p) * a * Real.log a) 0 x :=
            hasDerivAt_const x _
          have hterm3 : HasDerivAt (fun y : ℝ => p * y * Real.log y)
              (p * (Real.log x + 1)) x := by
            have h := (hmul_log hx_pos.ne').const_mul p
            simpa [mul_assoc] using h
          have hterm4 : HasDerivAt (fun y : ℝ => p * Real.log p * (y - a))
              (p * Real.log p) x := by
            have h := (hid.sub_const a).const_mul (p * Real.log p)
            simpa using h
          have htot := ((hterm1.fun_sub hterm2).fun_sub hterm3).fun_sub hterm4
          convert htot using 1
          dsimp [φ']
          rw [Real.log_mul hp.ne' hx_pos.ne']
          ring
        have hcont : ContinuousOn φ (Set.Icc a b) := fun x hx =>
          (hderiv x hx.1).continuousAt.continuousWithinAt
        have hdiff : ∀ x ∈ Set.Ioo a b, HasDerivAt φ (φ' x) x :=
          fun x hx => hderiv x hx.1.le
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab_lt hcont hdiff
        have hc_pos : 0 < c := lt_trans ha_pos hc.1
        have hpc_pos : 0 < p * c := mul_pos hp hc_pos
        have hpc_le : p * c ≤ (1 - p) * a + p * c := by
          have : 0 ≤ (1 - p) * a := by nlinarith
          linarith
        have hφ'c : 0 ≤ φ' c := by
          dsimp [φ']
          have hlog_le : Real.log (p * c) ≤ Real.log ((1 - p) * a + p * c) :=
            Real.log_le_log hpc_pos hpc_le
          nlinarith
        have hφa : φ a = 0 := by
          dsimp [φ]
          have : (1 - p) * a + p * a = a := by ring
          rw [this]
          ring
        have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
        have hφb_nonneg : 0 ≤ φ b := by
          rw [hφa, sub_zero] at hslope
          have : φ' c * (b - a) = φ b := by
            rw [hslope, div_mul_cancel₀ _ hba_pos.ne']
          rw [← this]
          exact mul_nonneg hφ'c hba_pos.le
        simpa [φ, m] using hφb_nonneg
  have hpos_scale : 0 < p * (-Real.log p) := mul_pos hp (neg_pos.mpr hLp)
  have hident :
      (((1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p)) + (b - a) -
        m * Real.logb p m / p) * (p * (-Real.log p)) =
      m * Real.log m - (1 - p) * a * Real.log a - p * b * Real.log b -
        p * Real.log p * (b - a) := by
    simp only [Real.logb]
    have hp_ne : p ≠ 0 := hp.ne'
    have hL_ne : Real.log p ≠ 0 := hLp.ne
    field_simp [hp_ne, hL_ne]
    ring
  have hprod_nonneg :
      0 ≤ (((1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p)) + (b - a) -
        m * Real.logb p m / p) * (p * (-Real.log p)) := by
    rw [hident]
    exact hphi
  have hsub_nonneg :
      0 ≤ ((1 - p) * (a * Real.logb p a / p) + p * (b * Real.logb p b / p)) + (b - a) -
        m * Real.logb p m / p :=
    nonneg_of_mul_nonneg_left hprod_nonneg hpos_scale
  linarith

/-- Russo's derivative formula for monotone families across all `p : ℝ`. -/
private theorem hasDerivAt_muFamily (n : ℕ) (F : Finset (Finset (Fin n)))
    (hF : IsMonotoneIncreasing F) (p : ℝ) :
    HasDerivAt (fun q => μFamily q F) (edgeBoundary n p F) p := by
  induction n with
  | zero =>
    have hmu_const : ∀ (q : ℝ) (S : Finset (Fin 0)), μ q S = 1 := by
      intro q S
      have hcard : #S = 0 := by
        have := card_le_n S
        omega
      simp [μ, hcard]
    have hfam_const : (fun q => μFamily q F) = fun _ => ∑ _S ∈ F, (1 : ℝ) := by
      funext q
      unfold μFamily
      exact Finset.sum_congr rfl fun S _ => hmu_const q S
    have hedge_zero : edgeBoundary 0 p F = 0 := by
      unfold edgeBoundary boundaryCount
      simp
    rw [hfam_const, hedge_zero]
    exact hasDerivAt_const p _
  | succ n ih =>
    have hfun : (fun q => μFamily q F) =
        fun q => (1 - q) * μFamily q (slice₀ F) + q * μFamily q (slice₁ F) := by
      funext q
      exact muFamily_succ q F
    rw [hfun, edgeBoundary_succ p hF]
    have hd0 := ih (slice₀ F) (slice₀_mono hF)
    have hd1 := ih (slice₁ F) (slice₁_mono hF)
    have h1mq : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := by
      simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
    have htot := (h1mq.fun_mul hd0).fun_add ((hasDerivAt_id' p).fun_mul hd1)
    convert htot using 1
    ring

private lemma muFamily_monotoneOn {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsMonotoneIncreasing F) {p₁ p₂ : ℝ}
    (hp₁ : 0 ≤ p₁) (h12 : p₁ ≤ p₂) (hp₂ : p₂ ≤ 1) :
    μFamily p₁ F ≤ μFamily p₂ F := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn (fun q => μFamily q F) (Set.Icc p₁ p₂) := fun q _ =>
      (hasDerivAt_muFamily n F hF q).continuousAt.continuousWithinAt
    have hdiff : ∀ q ∈ Set.Ioo p₁ p₂,
        HasDerivAt (fun r => μFamily r F) (edgeBoundary n q F) q :=
      fun q _ => hasDerivAt_muFamily n F hF q
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (fun q => μFamily q F) (fun q => edgeBoundary n q F)
        hlt hcont hdiff
    have hedge : 0 ≤ edgeBoundary n c F :=
      edgeBoundary_nonneg (le_trans hp₁ hc.1.le) (le_trans hc.2.le hp₂) F
    have hdiff_pos : 0 < p₂ - p₁ := sub_pos.mpr hlt
    have : edgeBoundary n c F * (p₂ - p₁) = μFamily p₂ F - μFamily p₁ F := by
      rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']
    have hsub : 0 ≤ μFamily p₂ F - μFamily p₁ F := by
      rw [← this]
      exact mul_nonneg hedge hdiff_pos.le
    linarith

private lemma muFamily_scale_lower_bound {n : ℕ} {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (F : Finset (Finset (Fin n))) :
    r ^ n * μFamily t F ≤ μFamily (r * t) F := by
  unfold μFamily
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  unfold μ
  have hS : #S ≤ n := card_le_n S
  have hr_pow : r ^ n ≤ r ^ #S := pow_le_pow_of_le_one hr0.le hr1 hS
  have h1mr : 1 - t ≤ 1 - r * t := by nlinarith
  have h1mt_nonneg : 0 ≤ 1 - t := by linarith
  have h1m_pow : (1 - t) ^ (n - #S) ≤ (1 - r * t) ^ (n - #S) :=
    pow_le_pow_left₀ h1mt_nonneg h1mr (n - #S)
  have ht_pow_nonneg : 0 ≤ t ^ #S := by positivity
  have hrS_nonneg : 0 ≤ r ^ #S := by positivity
  calc
    r ^ n * (t ^ #S * (1 - t) ^ (n - #S))
        ≤ r ^ #S * (t ^ #S * (1 - t) ^ (n - #S)) := by
      exact mul_le_mul_of_nonneg_right hr_pow (mul_nonneg ht_pow_nonneg (by positivity))
    _ ≤ r ^ #S * (t ^ #S * (1 - r * t) ^ (n - #S)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1m_pow ht_pow_nonneg) hrS_nonneg
    _ = (r * t) ^ #S * (1 - r * t) ^ (n - #S) := by
      rw [mul_pow, mul_assoc]

end Mathoverflow10799

/-! ## Part 3: Public Verbatim Target Theorems -/

@[expose] public section

namespace Hilbert17

open Real MvPolynomial

set_option linter.unusedVariables false in
/-- The Motzkin polynomial cannot be written as a sum of squares of polynomials. -/
theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 :=
  motzkin_not_sos_core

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
  induction n with
  | zero =>
    intro m
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    have hsub : F ⊆ {∅} := huniv ▸ Finset.subset_univ F
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · have hm : m = 0 := by simp [m, μFamily]
      rw [hm]
      simp [edgeBoundary_nonneg hp.le hp'.le]
    · have hm : m = 1 := by simp [m, μFamily, μ]
      rw [hm]
      simp [Real.logb, edgeBoundary_nonneg hp.le hp'.le]
  | succ n ih =>
    intro m
    have ha_nonneg : 0 ≤ μFamily p (slice₀ F) := muFamily_nonneg hp.le hp'.le _
    have hab : μFamily p (slice₀ F) ≤ μFamily p (slice₁ F) :=
      muFamily_mono_subset hp.le hp'.le (slice₀_subset_slice₁ hF)
    have ih0 : edgeBoundary n p (slice₀ F) ≥
        μFamily p (slice₀ F) * Real.logb p (μFamily p (slice₀ F)) / p :=
      ih (slice₀ F) (slice₀_mono hF)
    have ih1 : edgeBoundary n p (slice₁ F) ≥
        μFamily p (slice₁ F) * Real.logb p (slice₁ F |> μFamily p) / p :=
      ih (slice₁ F) (slice₁_mono hF)
    have hstep := two_point_isoperimetric_step hp hp' ha_nonneg hab
    have hm_eq : m = (1 - p) * μFamily p (slice₀ F) + p * μFamily p (slice₁ F) :=
      muFamily_succ p F
    rw [edgeBoundary_succ p hF, hm_eq]
    have h1mp : 0 ≤ 1 - p := by linarith
    have hcomb :
        (1 - p) * (μFamily p (slice₀ F) * Real.logb p (μFamily p (slice₀ F)) / p) +
          p * (μFamily p (slice₁ F) * Real.logb p (μFamily p (slice₁ F)) / p) ≤
        (1 - p) * edgeBoundary n p (slice₀ F) + p * edgeBoundary n p (slice₁ F) :=
      add_le_add (mul_le_mul_of_nonneg_left ih0 h1mp) (mul_le_mul_of_nonneg_left ih1 hp.le)
    linarith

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
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let M : ℝ := 1 + ε / Real.log 2
  have hM_gt1 : 1 < M := by
    dsimp [M]
    have : 0 < ε / Real.log 2 := div_pos hε hlog2
    linarith
  have hlogM_pos : 0 < Real.log M := Real.log_pos hM_gt1
  let C : ℝ := (Real.log M / Real.log 2 + 4) / ε
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro n hn F hF t ht0 ht1 ht_half
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlogn_ge
  let r : ℝ := (n : ℝ) ^ (-ε)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos (-ε)
  have hr_lt1 : r < 1 := by
    simpa [r] using Real.rpow_lt_rpow_of_exponent_lt hn_gt1 (neg_lt_zero.mpr hε)
  let p₀ : ℝ := r * t
  have hp₀_pos : 0 < p₀ := mul_pos hr_pos ht0
  have hp₀_lt_t : p₀ < t := by
    dsimp [p₀]
    nlinarith
  -- Lower and upper bounds on `μFamily q F` across `[p₀, t]`.
  have hm_p₀_lb : r ^ n * (1 / 2) ≤ μFamily p₀ F := by
    rw [← ht_half]
    exact muFamily_scale_lower_bound ht0 ht1 hr_pos hr_lt1.le F
  have hrn_pos : 0 < r ^ n * (1 / 2) := by positivity
  have hm_p₀_pos : 0 < μFamily p₀ F := lt_of_lt_of_le hrn_pos hm_p₀_lb
  -- Mean Value Theorem on `K(s) := -log(-log(μFamily (exp s) F))` over `[log p₀, log t]`.
  let s₀ : ℝ := Real.log p₀
  let s₁ : ℝ := Real.log t
  have hs_diff : s₁ - s₀ = ε * Real.log (n : ℝ) := by
    dsimp [s₁, s₀, p₀, r]
    rw [Real.log_mul hr_pos.ne' ht0.ne', Real.log_rpow hn_pos]
    ring
  have hs_lt : s₀ < s₁ := by
    have : 0 < s₁ - s₀ := by rw [hs_diff]; positivity
    linarith
  let K : ℝ → ℝ := fun s => -Real.log (-Real.log (μFamily (Real.exp s) F))
  let K' : ℝ → ℝ := fun s =>
    (edgeBoundary n (Real.exp s) F * Real.exp s) /
      (μFamily (Real.exp s) F * (-Real.log (μFamily (Real.exp s) F)))
  have hK_bounds : ∀ s ∈ Set.Icc s₀ s₁,
      p₀ ≤ Real.exp s ∧ Real.exp s ≤ t ∧
      0 < μFamily (Real.exp s) F ∧ μFamily (Real.exp s) F ≤ 1 / 2 ∧
      0 < -Real.log (μFamily (Real.exp s) F) := by
    intro s hs
    have hexp_ge : p₀ ≤ Real.exp s := by
      rw [← Real.exp_log hp₀_pos]; exact Real.exp_le_exp.mpr hs.1
    have hexp_le : Real.exp s ≤ t := by
      rw [← Real.exp_log ht0]; exact Real.exp_le_exp.mpr hs.2
    have hm_ge : μFamily p₀ F ≤ μFamily (Real.exp s) F :=
      muFamily_monotoneOn hF hp₀_pos.le hexp_ge (le_trans hexp_le ht1.le)
    have hm_le : μFamily (Real.exp s) F ≤ 1 / 2 := by
      rw [← ht_half]
      exact muFamily_monotoneOn hF (Real.exp_pos s).le hexp_le ht1.le
    have hm_pos : 0 < μFamily (Real.exp s) F := lt_of_lt_of_le hm_p₀_pos hm_ge
    have hm_lt1 : μFamily (Real.exp s) F < 1 := lt_of_le_of_lt hm_le (by norm_num)
    have hneg_log : 0 < -Real.log (μFamily (Real.exp s) F) :=
      neg_pos.mpr (Real.log_neg hm_pos hm_lt1)
    exact ⟨hexp_ge, hexp_le, hm_pos, hm_le, hneg_log⟩
  have hK_deriv : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt K (K' s) s := by
    intro s hs
    rcases hK_bounds s hs with ⟨_, _, hm_pos, _, hneg_log⟩
    have hd_exp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
    have hd_m : HasDerivAt (fun x => μFamily (Real.exp x) F)
        (edgeBoundary n (Real.exp s) F * Real.exp s) s :=
      (hasDerivAt_muFamily n F hF (Real.exp s)).comp s hd_exp
    have hd_u : HasDerivAt (fun x => -Real.log (μFamily (Real.exp x) F))
        (-((edgeBoundary n (Real.exp s) F * Real.exp s) / μFamily (Real.exp s) F)) s :=
      (hd_m.log hm_pos.ne').neg
    have hd_K := (hd_u.log hneg_log.ne').neg
    convert hd_K using 1
    dsimp [K']
    rw [neg_div, neg_neg, div_div]
  have hK_cont : ContinuousOn K (Set.Icc s₀ s₁) := fun s hs =>
    (hK_deriv s hs).continuousAt.continuousWithinAt
  have hK_diff : ∀ s ∈ Set.Ioo s₀ s₁, HasDerivAt K (K' s) s :=
    fun s hs => hK_deriv s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope K K' hs_lt hK_cont hK_diff
  -- Upper bound on `K s₁ - K s₀`.
  have hKs₁ : K s₁ = -Real.log (Real.log 2) := by
    dsimp [K, s₁]
    rw [Real.exp_log ht0, ht_half, one_div, Real.log_inv, neg_neg]
  have hneg_log_p₀_ub :
      -Real.log (μFamily p₀ F) ≤ Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ) := by
    have hlog_ge : Real.log (r ^ n * (1 / 2)) ≤ Real.log (μFamily p₀ F) :=
      Real.log_le_log hrn_pos hm_p₀_lb
    have hlog_val : Real.log (r ^ n * (1 / 2)) =
        -ε * (n : ℝ) * Real.log (n : ℝ) - Real.log 2 := by
      rw [Real.log_mul (pow_ne_zero n hr_pos.ne') (by norm_num),
        Real.log_pow, Real.log_rpow hn_pos, one_div, Real.log_inv]
      ring
    linarith
  have hneg_log_p₀_pos : 0 < -Real.log (μFamily p₀ F) := by
    simpa [s₀, Real.exp_log hp₀_pos] using (hK_bounds s₀ ⟨le_rfl, hs_lt.le⟩).2.2.2.2
  have hKs_diff_le : K s₁ - K s₀ ≤ C * (s₁ - s₀) := by
    have hKs₀ : K s₀ = -Real.log (-Real.log (μFamily p₀ F)) := by
      dsimp [K, s₀]
      rw [Real.exp_log hp₀_pos]
    rw [hKs₁, hKs₀]
    have hstep1 :
        -Real.log (Real.log 2) - -Real.log (-Real.log (μFamily p₀ F)) ≤
          Real.log ((Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2) := by
      have hnum_pos : 0 < Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ) := by positivity
      rw [Real.log_div hnum_pos.ne' hlog2.ne']
      have hle := Real.log_le_log hneg_log_p₀_pos hneg_log_p₀_ub
      linarith
    have hlogn_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have hexp := Real.add_one_le_exp (Real.log (n : ℝ))
      rw [Real.exp_log hn_pos] at hexp
      linarith
    have hratio_le :
        (Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2 ≤ M * (n : ℝ) ^ 3 := by
      have hdiv_eq :
          (Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2 =
            1 + (ε / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) := by
        field_simp [hlog2.ne']
      rw [hdiv_eq]
      have h1 : (ε / Real.log 2) * (n : ℝ) * Real.log (n : ℝ) ≤
          (ε / Real.log 2) * (n : ℝ) * (n : ℝ) := by
        have hcoeff : 0 ≤ (ε / Real.log 2) * (n : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_left hlogn_le_n hcoeff
      have h2 : 1 + (ε / Real.log 2) * (n : ℝ) * (n : ℝ) ≤ M * (1 + (n : ℝ) ^ 2) := by
        dsimp [M]
        have : 0 ≤ ε / Real.log 2 := by positivity
        have : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      have h3 : 1 + (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
        have : 0 ≤ ((n : ℝ) - 2) * (n : ℝ) ^ 2 := by
          have : 0 ≤ (n : ℝ) - 2 := by linarith
          positivity
        nlinarith
      have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt1
      calc
        1 + (ε / Real.log 2) * (n : ℝ) * Real.log (n : ℝ)
            ≤ 1 + (ε / Real.log 2) * (n : ℝ) * (n : ℝ) := by linarith
        _ ≤ M * (1 + (n : ℝ) ^ 2) := h2
        _ ≤ M * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 hM_pos.le
    have hratio_pos : 0 < (Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2 := by
      positivity
    have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt1
    have hstep2 :
        Real.log ((Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2) ≤
          Real.log M + 3 * Real.log (n : ℝ) := by
      calc
        Real.log ((Real.log 2 + ε * (n : ℝ) * Real.log (n : ℝ)) / Real.log 2)
            ≤ Real.log (M * (n : ℝ) ^ 3) := Real.log_le_log hratio_pos hratio_le
        _ = Real.log M + Real.log ((n : ℝ) ^ 3) :=
          Real.log_mul hM_pos.ne' (pow_ne_zero 3 hn_pos.ne')
        _ = Real.log M + 3 * Real.log (n : ℝ) := by
          rw [Real.log_pow]; push_cast; ring
    have hstep3 : Real.log M + 3 * Real.log (n : ℝ) ≤ C * (s₁ - s₀) := by
      rw [hs_diff]
      dsimp [C]
      have hCe : (Real.log M / Real.log 2 + 4) / ε * (ε * Real.log (n : ℝ)) =
          Real.log M * (Real.log (n : ℝ) / Real.log 2) + 4 * Real.log (n : ℝ) := by
        field_simp [hε.ne', hlog2.ne']
      rw [hCe]
      have hge1 : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2).mpr hlogn_ge
      have hM_mul : Real.log M ≤ Real.log M * (Real.log (n : ℝ) / Real.log 2) := by
        simpa using mul_le_mul_of_nonneg_left hge1 hlogM_pos.le
      linarith
    linarith
  -- Extract `p = exp s ∈ [p₀, t]` and verify `IsOptimalWith C p F`.
  let p : ℝ := Real.exp s
  rcases hK_bounds s ⟨hs.1.le, hs.2.le⟩ with ⟨hp_ge, hp_le, hm_pos, _, hneg_log⟩
  have hp_pos : 0 < p := Real.exp_pos s
  have hp_lt1 : p < 1 := lt_of_le_of_lt hp_le ht1
  have hK's_le : K' s ≤ C := by
    rw [hslope]
    have hs_pos : 0 < s₁ - s₀ := sub_pos.mpr hs_lt
    exact (div_le_iff₀ hs_pos).mpr hKs_diff_le
  refine ⟨p, hp_ge, hp_le, ?_⟩
  unfold IsOptimalWith
  dsimp only
  set m := μFamily p F
  have hdenom_pos : 0 < m * (-Real.log m) := mul_pos hm_pos hneg_log
  have hbound1 : edgeBoundary n p F * p ≤ C * (m * (-Real.log m)) :=
    (div_le_iff₀ hdenom_pos).mp hK's_le
  have hbound2 : edgeBoundary n p F ≤ C * (m * (-Real.log m)) / p :=
    (le_div_iff₀ hp_pos).mpr hbound1
  have hLp : Real.log p < 0 := Real.log_neg hp_pos hp_lt1
  have hrhs_eq : C * (m * (-Real.log m)) / p =
      C * Real.log (1 / p) * (m * Real.logb p m / p) := by
    rw [one_div, Real.log_inv, Real.logb]
    field_simp [hp_pos.ne', hLp.ne]
  linarith

end Mathoverflow10799

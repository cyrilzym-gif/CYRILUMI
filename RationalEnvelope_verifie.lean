/-!
CYRILUMI public standalone selection, 2026-12-15.
Mathematical antecedent: twinheterodox, Three simplifications in the
Alpoge-Claude argument for Dirichlet GRH, Proposition 2.1 (2026-11-21).
https://hexagonmath.org/2611.00828v1
Lean formalisation with substantial AI assistance; see AI-ASSISTANCE.md.
SPDX-License-Identifier: MIT
-/
/-
  CYRILUMI, phase IV. Copie de vérification de RationalEnvelope.lean.
  Les trois énoncés et l'import sont ceux de la pièce jointe de Claude.
  Deux ajustements de tactiques concernent rational_envelope et rat_le_log.
  Les commandes finales affichent les axiomes dont dépend chaque déclaration.
-/
import Mathlib

open Finset

/-- Pointwise bound: for `a ≤ s + sp`, `min (max (s - a) 0) R ≤ R * (s + sp - a) / (R + sp)`. -/
lemma phi_le (s sp R a : ℝ) (hsp : 0 ≤ sp) (hR : 0 < R) (ha : a ≤ s + sp) :
    min (max (s - a) 0) R ≤ R * (s + sp - a) / (R + sp) := by
  have hpos : 0 < R + sp := by linarith
  rw [le_div_iff₀ hpos]
  rcases le_total (s - a) 0 with h | h
  · rw [max_eq_right h, min_eq_left hR.le]
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr ha)]
  · rw [max_eq_left h]
    rcases le_total (s - a) R with h2 | h2
    · rw [min_eq_left h2]
      nlinarith [mul_nonneg hsp (sub_nonneg.mpr h2)]
    · rw [min_eq_right h2]
      nlinarith [mul_nonneg hR.le (sub_nonneg.mpr h2)]

/-- Jensen-type bound: a probability weight `w` on `S` with mean `s` and values `≤ s + sp`
    satisfies `E[min ((s - a)⁺, R)] ≤ sp * R / (sp + R)`. -/
theorem rational_envelope {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (h1 : ∑ i ∈ S, w i = 1) (s sp R : ℝ)
    (hsp : 0 ≤ sp) (hR : 0 < R)
    (hmean : ∑ i ∈ S, w i * a i = s) (hmax : ∀ i ∈ S, a i ≤ s + sp) :
    ∑ i ∈ S, w i * min (max (s - a i) 0) R ≤ sp * R / (sp + R) := by
  have hpos : 0 < R + sp := by linarith
  have hne : R + sp ≠ 0 := hpos.ne'
  have hne' : sp + R ≠ 0 := by linarith
  have key : ∀ i, w i * (R * (s + sp - a i) / (R + sp))
      = R / (R + sp) * ((s + sp) * w i - w i * a i) := by
    intro i
    field_simp
  calc ∑ i ∈ S, w i * min (max (s - a i) 0) R
      ≤ ∑ i ∈ S, w i * (R * (s + sp - a i) / (R + sp)) :=
        Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (phi_le s sp R (a i) hsp hR (hmax i hi)) (hw i hi)
    _ = ∑ i ∈ S, R / (R + sp) * ((s + sp) * w i - w i * a i) :=
        Finset.sum_congr rfl fun i _ => key i
    _ = R / (R + sp) * ((s + sp) * ∑ i ∈ S, w i - ∑ i ∈ S, w i * a i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = sp * R / (sp + R) := by
        rw [h1, hmean]; field_simp; ring

/-- The rational error term is below the logarithmic one: `x / (1 + x) ≤ log (1 + x)`. -/
lemma rat_le_log (x : ℝ) (hx : 0 < x) : x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp
    ring
  linarith

#print axioms phi_le
#print axioms rational_envelope
#print axioms rat_le_log

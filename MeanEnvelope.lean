/-
CYRILUMI public standalone selection, 2026-12-15.
Mathematical antecedent: twinheterodox, Three simplifications in the
Alpoge-Claude argument for Dirichlet GRH, Proposition 2.1 (2026-11-21).
https://hexagonmath.org/2611.00828v1
Lean formalisation with substantial AI assistance; see AI-ASSISTANCE.md.
SPDX-License-Identifier: MIT
-/

import RationalEnvelope_verifie

open Finset
noncomputable section
namespace Cyrilumi.PhaseIV

/-- A lower bound for the mean suffices. The cutoff may be zero. -/
theorem rational_envelope_of_mean_ge {ι : Type*} (S : Finset ι) (w a : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (h₁ : ∑ i ∈ S, w i = 1) (s sp R : ℝ)
    (hsp : 0 ≤ sp) (hR : 0 ≤ R) (hmean : s ≤ ∑ i ∈ S, w i * a i)
    (hmax : ∀ i ∈ S, a i ≤ s + sp) :
    ∑ i ∈ S, w i * min (max (s - a i) 0) R ≤ sp * R / (sp + R) := by
  rcases eq_or_lt_of_le hR with h | h
  · subst R
    simp
  let μ := ∑ i ∈ S, w i * a i
  have hs : s ≤ μ := hmean
  apply le_trans _ (rational_envelope S w a hw h₁ μ sp R hsp h rfl
    (fun i hi => (hmax i hi).trans (add_le_add_right hs sp)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (min_le_min_right R (max_le_max_right 0 (sub_le_sub_right hs (a i)))) (hw i hi)


#print axioms rational_envelope_of_mean_ge
end Cyrilumi.PhaseIV

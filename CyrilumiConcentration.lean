import CyrilumiEcarts

/-!
CYRILUMI · 25 décembre 2026
Projet de Cyril Szymanski avec ChatGPT et Codex.
Test extrême du passage à un majorant individuel. Les profils finis
ci-dessous ne sont pas présentés comme des réalisations arithmétiques.
-/
open Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.characterSumData
open Formalism.RankGapBounds.WeightedMeanData
open Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism.D5
open Formalism
noncomputable section
namespace Cyrilumi.Translates
variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- L'argument de positivité accepte exactement le budget total m B. -/
theorem budget_iff (z : ι → ℝ) (m b v B : ℝ)
    (hB : B = 2 * (Fintype.card ι : ℝ) * m * b * v) :
    umean z ≤ 2 * m^2 * b * v ↔ ∑ i, z i ≤ m * B := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  change (∑ i, z i) / (Fintype.card ι : ℝ) ≤ _ ↔ _
  rw [div_le_iff₀ hc, hB]
  ring_nf

theorem each_with_budget (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    (m b v B : ℝ) (hB : B = 2 * (Fintype.card ι : ℝ) * m * b * v)
    (ha : umean z ≤ 2 * m^2 * b * v) : ∀ t, z t ≤ m * B := by
  intro t
  exact (Finset.single_le_sum (f := z) (fun i _ => hz i) (Finset.mem_univ t)).trans
    ((budget_iff z m b v B hB).mp ha)

/-- Pour chaque borne moyenne positive, un profil la sature en un seul point. -/
theorem saturation (a : ℝ) (ha : 0 < a) (t : ι) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ umean z = a ∧
      z t = (Fintype.card ι : ℝ) * a ∧ (∀ i, i ≠ t → z i = 0) := by
  classical
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let z (i : ι) : ℝ := if i = t then (Fintype.card ι : ℝ) * a else 0
  refine ⟨z, ?_, ?_, by simp [z], fun i h => by simp [z, h]⟩
  · intro i
    unfold z
    split <;> positivity
  · change (∑ i, z i) / (Fintype.card ι : ℝ) = a
    rw [div_eq_iff hc.ne']
    simp [z, mul_comm]

/-- Une borne moyenne plus élevée peut laisser un translaté hors budget. -/
theorem sharp (m b v B a : ℝ) (hB : B = 2 * (Fintype.card ι : ℝ) * m * b * v)
    (ha : 0 < a) (hex : 2 * m^2 * b * v < a) (t : ι) :
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ umean z = a ∧ m * B < z t := by
  obtain ⟨z,hz,hmean,ht,_⟩ := saturation a ha t
  refine ⟨z,hz,hmean,?_⟩
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [ht, hB]
  linarith only [mul_lt_mul_of_pos_left hex hc]

#print axioms budget_iff
#print axioms each_with_budget
#print axioms saturation
#print axioms sharp
end Cyrilumi.Translates
end

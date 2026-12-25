import Mathlib

/-!
CYRILUMI · 25 décembre 2026 · Pertes admissibles à constante inchangée
Cyril Szymanski avec ChatGPT et Codex.

Les m termes sont la comparaison de départ et les m−1 passages de rang.
La réserve provient du facteur (2/3)^f lorsque les degrés sont exacts.
-/

open Finset
namespace Cyrilumi.Reserve

theorem uniform (k m f : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (b z : ℝ) (e : ℕ → ℝ)
    (h0 : b ≤ z) (hs : ∀ i, k < i → i ≤ k-1+m → e i ≤ z)
    (hz : (m : ℝ)*z ≤ (f : ℝ)*Real.log (3/2)) :
    b + (∑ i ∈ Ico (k+1) (k-1+m+1), e i) - (f : ℝ)*Real.log (3/2) ≤ 0 := by
  have hc : (Ico (k+1) (k-1+m+1)).card + 1 = m := by rw [Nat.card_Ico]; omega
  have hsum : (∑ i ∈ Ico (k+1) (k-1+m+1), e i) ≤
      ∑ _i ∈ Ico (k+1) (k-1+m+1), z := by
    refine sum_le_sum fun i hi => ?_
    have h := mem_Ico.mp hi
    exact hs i (by omega) (by omega)
  rw [sum_const,nsmul_eq_mul] at hsum
  have hm' : ((Ico (k+1) (k-1+m+1)).card : ℝ) + 1 = m := by exact_mod_cast hc
  apply sub_nonpos.mpr
  refine (add_le_add h0 hsum).trans ?_
  rw [← hm'] at hz
  linarith

theorem factor (f m : ℕ) (hm : 0 < m) :
    (m : ℝ) * ((f : ℝ) / m * Real.log (3/2)) = (f : ℝ) * Real.log (3/2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  field_simp

theorem minimum (f m : ℕ) (hm : 0 < m) (hmf : m ≤ f) :
    (3/2 : ℝ) ≤ Real.exp ((f : ℝ) / m * Real.log (3/2)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h : (1 : ℝ) ≤ (f : ℝ)/m := (one_le_div hm').mpr (by exact_mod_cast hmf)
  rw [← Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 3/2)]
  exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) h

/-- Une perte commune plus grande excède la réserve si toutes les étapes la saturent. -/
theorem sharp (f m : ℕ) (hm : 0 < m) (z : ℝ)
    (hz : (f : ℝ) / m * Real.log (3/2) < z) :
    (f : ℝ) * Real.log (3/2) < (m : ℝ) * z := by
  rw [← factor f m hm]
  exact mul_lt_mul_of_pos_left hz (by positivity)

#print axioms uniform
#print axioms factor
#print axioms minimum
#print axioms sharp
end Cyrilumi.Reserve

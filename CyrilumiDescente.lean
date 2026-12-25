import Mathlib

/-!
CYRILUMI · 25 décembre 2026 · Descente avec erreurs signées
Cyril Szymanski avec ChatGPT et Codex.

La première inégalité porte sur les objets terminaux de rang k.
À chaque rang supérieur, l'existence d'un seul prédécesseur suffit.
Le contrôle final porte sur la somme des erreurs, qui peuvent être négatives.
-/

open Finset
namespace Cyrilumi.Descente

theorem descend {α : Type*} (P : ℕ → α → Prop) (v : α → ℝ)
    (R e : ℕ → ℝ) (a b : ℝ) (k r : ℕ) (hkr : k ≤ r)
    (hR : ∀ i, k < i → i ≤ r → 0 ≤ R i)
    (base : ∀ y, P k y → a ≤ v y * Real.exp b)
    (step : ∀ i, k < i → i ≤ r → ∀ y, P i y →
      ∃ z, P (i-1) z ∧ v z * R i ≤ v y * Real.exp (e i)) :
    ∀ y, P r y → a * ∏ i ∈ Ico (k+1) (r+1), R i ≤
      v y * Real.exp (b + ∑ i ∈ Ico (k+1) (r+1), e i) := by
  induction r, hkr using Nat.le_induction with
  | base => simpa using base
  | succ j hj ih =>
    intro y hy
    obtain ⟨z,hz,hv⟩ := step (j+1) (by omega) le_rfl y hy
    rw [Nat.add_sub_cancel] at hz
    have H := ih (fun i hi hu => hR i hi (by omega))
      (fun i hi hu => step i hi (by omega)) z hz
    have hu : k+1 ≤ j+1 := by omega
    rw [prod_Ico_succ_top hu,sum_Ico_succ_top hu,← mul_assoc,← add_assoc,Real.exp_add]
    refine le_trans (mul_le_mul_of_nonneg_right H (hR _ (by omega) le_rfl)) ?_
    rw [mul_right_comm (v z),← mul_assoc (v y),mul_right_comm (v y)]
    exact mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le

/-- La perte due aux degrés s'ajoute à la somme des pertes sur les volumes. -/
theorem combine (a v d w I s t E : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hI : 0 ≤ I)
    (ha : a ≤ v * Real.exp s) (hd : d ≤ w * Real.exp t) (ha0 : 0 ≤ a)
    (he : s + t ≤ E) : a * I * d ≤ (v * I * w) * Real.exp E := by
  calc
    _ ≤ a * I * (w * Real.exp t) := mul_le_mul_of_nonneg_left hd (mul_nonneg ha0 hI)
    _ ≤ (v * Real.exp s) * I * (w * Real.exp t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hI) (by positivity)
    _ = (v * I * w) * Real.exp (s+t) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- Le passage au logarithme normalisé coûte exactement B fois E. -/
theorem shift (D d N B E : ℝ) (hD : 0 < D) (hd : 0 < d) (hN : 0 < N) :
    1 / N * Real.log (D * Real.exp (N * (B * E)) / d) =
      1 / N * Real.log (D / d) + B * E := by
  rw [mul_div_right_comm,Real.log_mul (div_pos hD hd).ne' (Real.exp_pos _).ne',
      Real.log_exp,mul_add,← mul_assoc,div_mul_cancel₀ _ hN.ne',one_mul]

#print axioms descend
#print axioms combine
#print axioms shift
end Cyrilumi.Descente

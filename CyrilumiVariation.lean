import Mathlib

/-!
CYRILUMI · 25 décembre 2026 · Variation du coût de H9
Cyril Szymanski avec ChatGPT et Codex. L'argument est une application
élémentaire de la convexité de la partie positive à une famille finie.
-/

open Finset
namespace Cyrilumi.Variation

variable {n : ℕ}

noncomputable def cost (x : Fin n → ℝ) (s : ℝ) :=
  (∑ j, max (s - x j) 0) / (n : ℝ)

noncomputable def share (x : Fin n → ℝ) (s : ℝ) :=
  ((univ.filter fun j => x j < s).card : ℝ) / (n : ℝ)

/-- La part des pentes strictement sous le seuil donne une pente d'appui. -/
theorem support (x : Fin n → ℝ) (s t : ℝ) :
    share x s * (t-s) ≤ cost x t - cost x s := by
  unfold cost share
  rw [← sub_div,div_mul_eq_mul_div,← sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he : ((univ.filter fun j => x j < s).card : ℝ) * (t-s) =
      ∑ j : Fin n, if x j < s then t-s else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
  rw [he]
  refine sum_le_sum fun j _ => ?_
  split
  · next h =>
      rw [max_eq_left (sub_nonneg.mpr h.le)]
      linarith only [le_max_left (t-x j) 0]
  · next h =>
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),sub_zero]
      exact le_max_right _ _

theorem two_sided (x : Fin n → ℝ) (s t : ℝ) :
    share x s * (t-s) ≤ cost x t - cost x s ∧
    cost x t - cost x s ≤ share x t * (t-s) := by
  refine ⟨support x s t,?_⟩
  linarith only [support x t s]

theorem same_share (x : Fin n → ℝ) (s t : ℝ) (h : share x s = share x t) :
    cost x t - cost x s = share x s * (t-s) := by
  obtain ⟨hl,hu⟩ := two_sided x s t
  rw [← h] at hu
  exact le_antisymm hu hl

/-- Une majoration par ensemble conserve le signe de chaque changement. -/
theorem total {ι : Type*} (I : Finset ι) (m : ι → ℕ) (x : ∀ i, Fin (m i) → ℝ)
    (s t : ι → ℝ) (B : ℝ)
    (h : (∑ i ∈ I, cost (x i) (s i)) +
      (∑ i ∈ I, share (x i) (t i) * (t i-s i)) ≤ B) :
    (∑ i ∈ I, cost (x i) (t i)) ≤ B := by
  refine le_trans ?_ h
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [(two_sided (x i) (s i) (t i)).2]

/-- En franchissant une pente, l'estimation avec la seule part initiale échoue. -/
theorem crossing :
    share (fun _ : Fin 1 => (0:ℝ)) 0 * (1-0) <
      cost (fun _ : Fin 1 => (0:ℝ)) 1 - cost (fun _ : Fin 1 => (0:ℝ)) 0 := by
  norm_num [share,cost]

#print axioms support
#print axioms two_sided
#print axioms same_share
#print axioms total
#print axioms crossing
end Cyrilumi.Variation

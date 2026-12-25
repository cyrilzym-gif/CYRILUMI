import Mathlib

/-!
CYRILUMI · 25 décembre 2026 · Télescopage sur une plage finie de rangs
Cyril Szymanski avec ChatGPT et Codex. L'égalité des rapports et la
positivité des facteurs sont des hypothèses de ce calcul algébrique.
-/

open Finset
namespace Cyrilumi.Masses

/-- La positivité initiale stricte découle du premier rapport.
La convention de division par zéro dans Lean rend cette étape nécessaire. -/
theorem finite_ratios (a R : ℕ → ℝ) (k r : ℕ) (hkr : k < r)
    (h0 : 0 ≤ a k)
    (hp : ∀ i, k < i → i ≤ r → 0 < R i)
    (hq : ∀ i, k < i → i ≤ r → a i / a (i - 1) = R i) :
    ∀ j, k ≤ j → j ≤ r → 0 < a j ∧
      a j = a k * ∏ i ∈ Ico (k + 1) (j + 1), R i := by
  have step (i : ℕ) (hi : k < i) (hu : i ≤ r) :
      a (i - 1) ≠ 0 ∧ a i = a (i - 1) * R i := by
    have q := hq i hi hu
    have hn : a (i - 1) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at q
      exact (hp i hi hu).ne q
    exact ⟨hn, by rw [div_eq_iff hn] at q; rw [q, mul_comm]⟩
  have hn := (step (k + 1) (by omega) (by omega)).1
  rw [Nat.add_sub_cancel] at hn
  have ht := lt_of_le_of_ne h0 (Ne.symm hn)
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simp [ht]
  | succ j hj ih =>
    intro h
    obtain ⟨hpj, he⟩ := ih (by omega)
    have e := (step (j + 1) (by omega) h).2
    rw [Nat.add_sub_cancel] at e
    rw [e]
    refine ⟨mul_pos hpj (hp _ (by omega) h), ?_⟩
    rw [he, prod_Ico_succ_top (show k + 1 ≤ j + 1 by omega), mul_assoc]

/-- Dans le modèle où r = k - 1 + m, seuls m - 1 rapports interviennent. -/
theorem number_of_ratios (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (Ico (k + 1) (k - 1 + m + 1)).card = m - 1 := by
  rw [Nat.card_Ico]
  omega

/-- Avec un seul rang, les hypothèses sur les rapports sont vides. -/
theorem no_step (k : ℕ) :
    ∃ a R : ℕ → ℝ, 0 ≤ a k ∧ (∀ i, k < i → i ≤ k → 0 < R i ∧ a i / a (i - 1) = R i)
      ∧ ¬ 0 < a k := by
  exact ⟨fun _ => 0, fun _ => 1, le_rfl, fun _ h h' => (not_lt_of_ge h' h).elim, lt_irrefl _⟩

#print axioms finite_ratios
#print axioms number_of_ratios
#print axioms no_step
end Cyrilumi.Masses

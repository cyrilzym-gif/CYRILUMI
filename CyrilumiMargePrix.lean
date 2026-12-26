import CyrilumiChoixCommun

/-!
CYRILUMI · Tolérance du test de prix
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les échelles, tailles et budgets sont ceux de la formalisation Alpöge
et Claude, ab0b7522. Le gain ci-dessous utilise la croissance du budget
de division lorsqu'on remplace C par C+1. Aucun changement de e ou de CH.
-/
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers

noncomputable section
namespace Cyrilumi.Cotes.Representations
variable {eps : ℝ} {D : D7} {L : SizeData₂ D}

theorem price_increment (hs : SizesAt L) (C e : ℝ) (j : D.what₂.Word) :
    limitAt L C e j + L.sc.b * L.sc.x ^ (e * L.sc.eps) ≤ limitAt L (C+1) e j := by
  have hb : 0 ≤ L.sc.b := (Real.exp_pos _).le
  have hx := sc_x_pos L
  have hl : 1 ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
  have hf : (1:ℝ) ≤ D.R.f := by rw [f_eq]; linarith [n_pos hs.1]
  have hm : (1:ℝ) ≤ D.R.m := by
    have h : (2:ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
    linarith only [h]
  have hB : L.sc.b ≤ L.B0 := by
    change L.sc.b ≤ (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L
    calc
      _ = 1 * 1 * L.sc.b * 1 := by ring
      _ ≤ _ := by gcongr
  have hN : 0 ≤ L.Nc := by
    change 0 ≤ (D.host.T2.card : ℝ) * D.R.k * L.sc.b * L.sc.L /
        ((D.R.n : ℝ) * rankBudget D.R L.sc.x L.sc.eps)
    unfold rankBudget
    positivity
  have ha := a_nonneg L
  have hla := (La_bounds hs.1 hs.2.2.1 hs.2.2.2.2.2.2.1).1
  have hmain : 0 ≤ (D.host.TT.card : ℝ) * L.sc.a * L.La := by positivity
  have hinc : L.sc.b * L.sc.x ^ (e * L.sc.eps) ≤
      (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps) := by
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
    have h := hB.trans (le_add_of_nonneg_right hN)
    exact h.trans (le_mul_of_one_le_left (hb.trans h) hm)
  unfold limitAt
  linarith only [hmain,hinc]

theorem scale_slack (Fm : FamP eps) (B α e : ℝ) (ha : 0 ≤ α) (ha' : α < 1) :
    ∃ r : ℝ, ∀ x ≥ r, Fm.x1 < x ∧ ∀ i : Fm.Ix x,
      x ^ B * (Fm.L x i).sc.b ^ α + 1 + lam0 (Fm.D x i) ≤
        (Fm.L x i).sc.b * x ^ (e * eps) := by
  let M := max B 16
  have hd : 0 < 1 - α := sub_pos.mpr ha'
  obtain ⟨r,hr⟩ := power_by_scale Fm ((M + 1 - e * eps) / (1 - α))
  refine ⟨max r 10,fun x hx => ?_⟩
  obtain ⟨hf,hpow⟩ := hr x (le_of_max_le_left hx)
  have h10 := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith only [h10]
  have hx0 := one_pos.trans_le hx1
  refine ⟨hf,fun i => ?_⟩
  let b := (Fm.L x i).sc.b
  have hb : 1 ≤ b := one_le_b (Fm.L x i)
  have hb0 := zero_le_one.trans hb
  have hba := Real.one_le_rpow hb ha
  have hm : x ^ (16 : ℕ) ≤ x ^ M := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; exact le_max_right _ _)
  have hm' := hm.trans (le_mul_of_one_le_right (Real.rpow_nonneg hx0.le _) hba)
  have hB := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx1 (show B ≤ M from le_max_left _ _))
    (Real.rpow_nonneg hb0 α)
  have hG := level_log_poly (Fm.L x i) (Fm.sizes x hf i).2.2.1 (sizeG_of_family Fm hf i)
  rw [Fm.L_x x i hf] at hG
  have hd' : x ^ (M + 1 - e * eps) ≤ b ^ (1 - α) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hx0.le _) (hpow i) hd.le
    rw [← Real.rpow_mul hx0.le, div_mul_cancel₀ _ hd.ne'] at h
    exact h
  change x ^ B * b ^ α + 1 + lam0 (Fm.D x i) ≤ b * x ^ (e * eps)
  calc
    _ ≤ 10 * (x ^ M * b ^ α) := by linarith only [hB,hm',hG,one_le_pow₀ hx1 (n := 16)]
    _ ≤ x * (x ^ M * b ^ α) := mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = x ^ (M + 1 - e * eps) * b ^ α * x ^ (e * eps) := by
      rw [mul_right_comm (x ^ (M + 1 - e * eps)),← Real.rpow_add hx0,
        sub_add_cancel,Real.rpow_add hx0,Real.rpow_one]
      ring
    _ ≤ b ^ (1 - α) * b ^ α * x ^ (e * eps) := by gcongr
    _ = b * x ^ (e * eps) := by rw [← Real.rpow_add (one_pos.trans_le hb),sub_add_cancel,Real.rpow_one]

/-- Avec C libre et e fixé, on peut tester le coût seul en tolérant
une erreur égale à une puissance de x fois une puissance de b d'exposant
strictement inférieur à un. -/
def ApproxOn (R : Rule) (Fm : FamP eps) (A e B α : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∀ S, Admitted R (Fm.L x i) S →
    ∃ j, (∀ k, wordScore (Fm.L x i) k ≤ wordScore (Fm.L x i) j) ∧
      ∃ s ≤ baseCut Fm x i A, jointCost S.p s ≤
        limitAt (Fm.L x i) C e j + x ^ B * (Fm.L x i).sc.b ^ α

theorem prices_iff_approx (R : Rule) (Fm : FamP eps) (A e B α : ℝ)
    (ha : 0 ≤ α) (ha' : α < 1) :
    PricesOn R Fm A e ↔ ApproxOn R Fm A e B α := by
  constructor
  · rintro ⟨C,r,h⟩
    refine ⟨C,max r 1,fun x hx i S hS => ?_⟩
    obtain ⟨j,hj,s,hst,hp⟩ := h x (le_of_max_le_left hx) i S hS
    refine ⟨j,hj,s,hst,?_⟩
    have hl : 0 ≤ lam0 (Fm.D x i) := Real.log_natCast_nonneg _
    have hx0 := zero_le_one.trans (le_of_max_le_right hx)
    have hb := zero_le_one.trans (one_le_b (Fm.L x i))
    have herr : 0 ≤ x ^ B * (Fm.L x i).sc.b ^ α := by positivity
    linarith only [hl,herr,hp]
  · rintro ⟨C,r,h⟩
    obtain ⟨t,ht⟩ := scale_slack Fm B α e ha ha'
    refine ⟨C+1,max r t,fun x hx i S hS => ?_⟩
    obtain ⟨j,hj,s,hst,hp⟩ := h x (le_of_max_le_left hx) i S hS
    obtain ⟨hf,hs⟩ := ht x (le_of_max_le_right hx)
    have hin := price_increment (Fm.sizes x hf i) C e j
    rw [Fm.L_x x i hf,Fm.L_eps] at hin
    refine ⟨j,hj,s,hst,?_⟩
    linarith only [hs i,hin,hp]

#print axioms price_increment
#print axioms scale_slack
#print axioms prices_iff_approx
end Cyrilumi.Cotes.Representations
end

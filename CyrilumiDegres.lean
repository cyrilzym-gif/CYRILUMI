import Orthogonalite

/-!
CYRILUMI · 25 décembre 2026 · Degré exact des lignes de H4 sous deux hypothèses
Cyril Szymanski avec ChatGPT et Codex.

Dépend du module local Orthogonalite. Les résultats d'existence et de calcul
du degré à grand écart sont les deux hypothèses explicites de la preuve.
Les paramètres, les identifications et le modèle proviennent de la preuve
longue d'Alpöge et Claude.
-/

noncomputable section
namespace Formalism.MainNotions.StandardLattice
open Formalism.BasicNotions Formalism.MainNotions.S Finset
open PI.UnitaryGroupMassFormula.HCFdegRGap
open ReciprocityTheory.ChartRestriction.DS

theorem sufficient_for_both (n p q : ℝ) (hn : 0 ≤ n) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    max (2*n) (8*n*min p q) < 32*n*p*q+3 ∧ 32*n*p*q+2 < 32*n*p*q+3 := by
  have hpq : 1 ≤ p*q := one_le_mul_of_one_le_of_one_le hp hq
  have hm : min p q ≤ p*q :=
    (min_le_left _ _).trans (le_mul_of_one_le_right (by linarith) hq)
  rw [max_lt_iff]
  have h1 := mul_le_mul_of_nonneg_left hpq hn
  have h2 := mul_le_mul_of_nonneg_left hm hn
  constructor
  · constructor <;> linarith
  · linarith

theorem exact_degree_at (hEx : G2.LargeGapExistence) (hHC : HCFdegRGap)
    (D : D7) (hc : cdScaleTie D) (hd : dsigTie D) (ρ : D.what₂.Tau)
    (hg : GapAtLeast (rowSgn D) (rowLam D ρ) (exactGap D)) :
    D.dsig ρ = dimV (rowLam D ρ) := by
  have hn : 2 * D.R.rS + D.R.k + 1 = D.R.r := (rank_dimension_identity D.R).trans (rank_eq_sum D).symm
  have hp : pOf (epsSH D.R) = pY D := by
    change nPlus _ = _
    rw [sign_vector_eq_line_sign,count_plus_finCast,count_plus_line_sign]
  have hq : qOf (epsSH D.R) = qY D := by
    change nMinus _ = _
    rw [sign_vector_eq_line_sign,count_minus_finCast,count_minus_line_sign]
  have hp1 : 1 ≤ pOf (epsSH D.R) := by
    rw [hp]
    have := D.R.k_ge
    unfold pY
    simp only [Ranks.sigY0]
    omega
  have hq1 : 1 ≤ qOf (epsSH D.R) := by
    rw [hq]
    unfold qY
    simp only [Ranks.sigY0]
    omega
  have hb := sufficient_for_both (D.R.r : ℝ) (pY D) (qY D) (by positivity)
    (by rw [← hp]; exact_mod_cast hp1) (by rw [← hq]; exact_mod_cast hq1)
  have hc' := line_param_harish_chandra D ρ
  have hg' : Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamSH D.R (D.hc ρ)) (exactGap D) := by
    rw [sign_vector_eq_line_sign,param_vector_eq_line_param]
    exact gapAtLeast_finCast _ _ _ _ hg
  have hex := hEx _ _ _ hc' _ hg' (Or.inr (by
    unfold S7.q0
    rw [Nat.cast_min,hp,hq,hn]
    exact hb.1))
  obtain ⟨H,i1,i2,σ,hσ,hF⟩ := dsigEx_at D hd ρ hex
  haveI : Nontrivial H := hσ.2.1
  obtain ⟨w,hw⟩ := exists_ne (0 : H)
  have big : 32 * ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) * (pOf (epsSH D.R) : ℝ) *
      (qOf (epsSH D.R) : ℝ) + 2 < exactGap D := by
    rw [hp,hq,hn]
    exact hb.2
  have h := hHC D.cd D.s.cdScale ((RT.cdScaleTie_iff D).mp hc)
    _ _ _ _ hp1 hq1 hc' hg' big H σ w hσ hw
  rw [formal_degree_of_eq _ _ _ hF w hw,← dimV_eq_fdegHC _ hc'.1,param_vector_eq_line_param,
    dim_weyl_finCast] at h
  exact h

theorem exact_degree_fam (hEx : G2.LargeGapExistence) (hHC : HCFdegRGap)
    {eps : ℝ} (Fm : FamP eps) (he : 0 < eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∀ ρ,
      (Fm.D x i).dsig ρ = dimV (rowLam (Fm.D x i) ρ) := by
  obtain ⟨x0,hx0⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop he).eventually_ge_atTop (35 * max 5 (Fm.CYL+1)))
  refine ⟨max x0 (max 3 (Fm.x1+1)), fun x hx i ρ => ?_⟩
  have hx3 := le_of_max_le_left (le_of_max_le_right hx)
  have hx1 : Fm.x1 < x := by have := le_of_max_le_right (le_of_max_le_right hx); linarith
  refine exact_degree_at hEx hHC _ (Fm.ties x i).cdScale_tie (Fm.ties x i).dsig_tie ρ ?_
  refine sufficient_gap _ _ _ _ _ (GlobalTheoryTheory.JDB.dataB_fam Fm x hx3 hx1 i) ?_ ρ
  unfold Scale.L
  rw [Fm.L_eps x i,Fm.L_x x i hx1]
  exact hx0 x (le_of_max_le_left hx)

def degreeCredit (D : D7) : ℝ := (D.R.f : ℝ) * Real.log (3/2)

theorem realize_credit (D : D7) (h : ∀ ρ, D.dsig ρ = dimV (rowLam D ρ)) :
    DegreeLoss D (-degreeCredit D) := by
  have h0 : (0 : ℝ) < 3/2 := by norm_num
  have hr : Real.exp (-degreeCredit D) = (2/3 : ℝ)^D.R.f := by
    unfold degreeCredit
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log h0,← inv_pow]
    norm_num
  unfold DegreeLoss
  rw [hr,mul_comm]
  exact le_of_eq (by simp_rw [h])

#print axioms exact_degree_at
#print axioms exact_degree_fam
#print axioms realize_credit
end Formalism.MainNotions.StandardLattice
end

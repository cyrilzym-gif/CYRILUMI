import H4Demi

/-!
CYRILUMI · H4 sur une famille fixée, 26 décembre 2026
Cyril Szymanski avec ChatGPT et Codex.

Données et formules de la formalisation Alpöge et Claude, révision ab0b7522.
On utilise les modules de travail Agregat, CyrilumiDegres et H4Demi.
Le degré est déterminé sur toute la queue de la famille à partir des deux
entrées externes de grand écart. Ni ces entrées ni la minoration du volume
de rang maximal ne sont démontrées ici. Aucun changement de famille.
-/

noncomputable section
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Formalism.L2.Theta Finset

/-- Volume de la seule signature de départ, avec le facteur de la
minoration de Vandermonde et sans perte logarithmique additionnelle. -/
def VolumeAtTop (D : D7) : Prop :=
  (2/3 : ℝ)^D.R.f * referenceMass D ≤ volY0 D

/-- Les trois clauses de la demi-descente indépendantes du degré. -/
def HalfVolumes (D : D7) : Prop :=
  MassToP D ∧ DefiniteAtP D ∧ NegativeRatios D

theorem top_of_half_volumes (D : D7) (h : HalfVolumes D) : VolumeAtTop D := by
  let _ := D.host.cmStar
  have hv := volume_via_negative D h.1 h.2.1 h.2.2
  have hy : 0 ≤ volY0 D := (D.vol_pos _).le
  have ht : (2/3 : ℝ)^D.R.f ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht0 : 0 ≤ (2/3 : ℝ)^D.R.f := by positivity
  exact (mul_le_mul_of_nonneg_left hv ht0).trans (mul_le_of_le_one_left hy ht)

/-- À degré exact, l'indice et le produit des degrés se simplifient.
La positivité de l'indice utilise uniquement l'identification de Dstar. -/
theorem aggregate_zero_iff_top (D : D7) (sc : Scale) (hs : FactDstar D)
    (hd : ∀ ρ, D.dsig ρ = dimV (rowLam D ρ)) :
    Aggregate D sc 0 ↔ VolumeAtTop D := by
  let _ := D.host.cmStar
  have hw : 0 < ∏ ρ, D.dsig ρ := Finset.prod_pos fun ρ _ => D.dsig_pos ρ
  have hI : 0 < idxSig D (D.host.g 0) (D.host.g 1) := by
    have hq : 0 < DstarD D := by
      rw [← hs, ← D.Dstar_eq D.u₀]
      exact (D.mem D.u₀).A.Dstar_pos
    have hy : 0 ≤ volY0 D := (D.vol_pos _).le
    unfold DstarD DstarP at hq
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hy h) hw.le)) hq
  unfold Aggregate adjusted DstarD DstarP VolumeAtTop
  rw [zero_mul, mul_zero, Real.exp_zero, mul_one]
  simp_rw [← hd]
  rw [mul_le_mul_iff_left₀ hw, mul_le_mul_iff_left₀ hI]

#print axioms top_of_half_volumes
#print axioms aggregate_zero_iff_top
end Formalism.MainNotions.StandardLattice
end

noncomputable section
namespace Cyrilumi.CreditFinal
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk Formalism.MainNotions.flipTwoThree
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits

variable (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    {eps : ℝ} (Fm : FamP eps) (hp : 0 < eps)

include hEx hHC hp

/-- Le seuil ne dépend pas de l'indice i. Les témoins de H3 et H9
peuvent donc être restreints au maximum de leur seuil et de celui-ci. -/
theorem aggregate_iff_top_eventually :
    ∃ b : ℝ, ∀ x ≥ b, ∀ i : Fm.Ix x,
      Aggregate (Fm.D x i) (Fm.L x i).sc 0 ↔ VolumeAtTop (Fm.D x i) := by
  obtain ⟨t,ht⟩ := exact_degree_fam hEx hHC Fm hp
  refine ⟨max t (Fm.x1 + 1), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by have := le_of_max_le_right hx; linarith
  exact aggregate_zero_iff_top _ _ (factDstar_fam Fm x hx1 i) (ht x (le_of_max_le_left hx) i)

theorem pair_of_top_volume (he : eps < 1 / 52) (ht : TuSize Fm)
    (x₀ : ℝ) (h : ∀ x ≥ x₀, ∀ i : Fm.Ix x, VolumeAtTop (Fm.D x i)) :
    LevelPairFCyrilumi Fm := by
  obtain ⟨b,hb⟩ := aggregate_iff_top_eventually hEx hHC Fm hp
  refine pair_of_lower Fm (volume_of_aggregate Fm hp he ?_) ht
  refine ⟨0,max x₀ b,fun x hx i => ?_⟩
  exact (hb x (le_of_max_le_right hx) i).mpr (h x (le_of_max_le_left hx) i)

theorem pair_of_half_volumes (he : eps < 1 / 52) (ht : TuSize Fm)
    (x₀ : ℝ) (h : ∀ x ≥ x₀, ∀ i : Fm.Ix x, HalfVolumes (Fm.D x i)) :
    LevelPairFCyrilumi Fm :=
  pair_of_top_volume hEx hHC Fm hp he ht x₀ fun x hx i =>
    top_of_half_volumes _ (h x hx i)

#print axioms aggregate_iff_top_eventually
#print axioms pair_of_top_volume
#print axioms pair_of_half_volumes
end Cyrilumi.CreditFinal
end

import CyrilumiTemoin

/-!
CYRILUMI · Choisir la famille après avoir réuni les contraintes
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
DesignExists, Closed et la hiérarchie des constantes sont issus de
ParamsHeightRankConstant, formalisation Alpöge et Claude, ab0b7522.
La preuve ne construit pas les familles de DesignExists.
-/
noncomputable section
namespace Cyrilumi.CreditFinal
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk UpperTheory.Top
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits
open Cyrilumi.Cotes.Representations Cyrilumi.Portee

/-- La coupure peut dépendre de toutes les constantes extérieures.
On impose la marge sur CH avant que la famille soit choisie. -/
theorem budget_outer (𝒞 : FamClass) (A : List ℝ → ℝ) :
    Closed 𝒞 (fun Fm CH => max (A Fm.cOut) (scalePower Fm.Ct) + 1 ≤ CH) := by
  refine ⟨1,one_pos,fun _ _ _ =>
    ⟨⟨1,fun _ => 1,fun l => max (A l) (scalePower (l.getD 0 0)) + 1,fun _ => 1⟩,?_⟩⟩
  intro Fm CH _ h
  exact h.2.2.1 CH (by simp [FamP.cMid])

def TopOn {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ x₄ : ℝ, ∀ x ≥ x₄, ∀ i : Fm.Ix x, VolumeAtTop (Fm.D x i)

/-- Les constantes des trois contrôles sont indépendantes.
Q permet de conserver d'autres contraintes sur la même famille.
Une estimation de prix peut être restreinte aux familles portant déjà
les témoins des deux premiers contrôles. -/
theorem select_common
    (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    (𝒟 : FamClass) (C0 e : ℝ) (A : List ℝ → ℝ) (R : Rule)
    (Q : ∀ {eps : ℝ}, FamP eps → ℝ → Prop)
    (design : DesignExists 𝒟 C0)
    (vol : Closed (Ready 𝒟 C0) (fun Fm _ => TopOn Fm))
    (maps : Closed (Ready 𝒟 C0) (fun Fm _ => TopOn Fm → MapsOn R Fm e))
    (cost : Closed (Ready 𝒟 C0) (fun Fm _ =>
      TopOn Fm → MapsOn R Fm e → PricesOn R Fm (A Fm.cOut) e))
    (other : Closed (Ready 𝒟 C0) Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps < δ →
      ∃ (Fm : FamP eps) (CH : ℝ),
        𝒟 Fm ∧ 0 ≤ CH ∧ ChosenE Fm C0 CH ∧ TuSize Fm ∧ DGamSize Fm ∧ Q Fm CH ∧
        (∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
          Aggregate (Fm.D x i) (Fm.L x i).sc 0 ∧
          Aligned (Fm.L x i) (baseCut Fm x i (A Fm.cOut)) C e) ∧
        LevelPairFCyrilumi Fm ∧ Cyrilumi.Cotes.FixedDivision Fm e CH := by
  have joined := (budget_outer (Ready 𝒟 C0) A).and (vol.and (maps.and (cost.and other)))
  obtain ⟨a,ha,rows⟩ := joined
  obtain ⟨b,hb,build⟩ := design
  refine ⟨min (min a b) (1/52),lt_min (lt_min ha hb) (by norm_num),?_⟩
  intro eps he hlt
  have small := hlt.trans_le (min_le_left _ _)
  obtain ⟨K,hK⟩ := rows eps he (small.le.trans (min_le_left _ _))
  obtain ⟨Fm,CH,hcl,hCH,hLarge,hCh,hTu,hDG⟩ :=
    build eps he (small.le.trans (min_le_right _ _)) K
  obtain ⟨ha',hv,hm,hc,hother⟩ := hK Fm CH ⟨hcl,⟨CH,hCh⟩,hTu,hDG⟩ hLarge
  obtain ⟨C,x₃₉,h⟩ := align_family R Fm (hm hv) (hc hv (hm hv))
  obtain ⟨x₄,htop⟩ := hv
  obtain ⟨htail,hpair,hdiv⟩ :=
    simultaneous hEx hHC Fm he (hlt.trans_le (min_le_right _ _)) hTu ha' htop h
  exact ⟨Fm,CH,hcl,hCH,hCh,hTu,hDG,hother,⟨C,htail⟩,hpair,hdiv⟩

#print axioms budget_outer
#print axioms select_common
end Cyrilumi.CreditFinal
end

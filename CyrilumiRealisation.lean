import Mesures
import CyrilumiDegres
import CyrilumiReserve

/-!
CYRILUMI · 25 décembre 2026 · Raccord avec les données de construction
Cyril Szymanski avec ChatGPT et Codex. L'interface de la preuve longue
d'Alpöge et Claude est reprise dans les modules locaux Mesures et Orthogonalite.
Les hypothèses sont explicites dans les types de rh_of_recorded et rh_of_gaps.
-/

noncomputable section
namespace Formalism.MainNotions.StandardLattice
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Theta

def commonLoss (D : D7) : ℝ := (D.R.f : ℝ) / D.R.m * Real.log (3/2)

def ApproxVolumes (D : D7) : Prop :=
  StartVolume D (commonLoss D) ∧ OneStep D (fun _ => commonLoss D)

theorem commonLoss_ok (D : D7) : (3/2 : ℝ) ≤ Real.exp (commonLoss D) :=
  Cyrilumi.Reserve.minimum _ _ (by have := D.R.two_le_m; omega) D.R.m_le_f

theorem route_with_credit (D : D7) (sc : Scale) (hv : ApproxVolumes D)
    (hd : ∀ ρ, D.dsig ρ = dimV (rowLam D ρ)) : RouteInput D sc 0 := by
  have hm : 0 < D.R.m := by have := D.R.two_le_m; omega
  have hk : 1 ≤ D.R.k := by have := D.R.k_ge; omega
  refine ⟨commonLoss D,-degreeCredit D,fun _ => commonLoss D,hv.1,hv.2,realize_credit D hd,?_⟩
  rw [zero_mul,mul_zero,rank_eq_sum,← sub_eq_add_neg]
  exact Cyrilumi.Reserve.uniform D.R.k D.R.m D.R.f hk hm _ (commonLoss D) _ le_rfl
    (fun _ _ _ => le_rfl) (Cyrilumi.Reserve.factor _ _ hm).le

theorem recorded_degree (D : D7) (hd : DsigHC D) (ρ : D.what₂.Tau) :
    D.dsig ρ = dimV (rowLam D ρ) := by
  rw [hd ρ,← dimV_eq_fdegHC _ (line_param_harish_chandra D ρ).1,
      param_vector_eq_line_param,dim_weyl_finCast]

theorem start_of_definite (D : D7) (h : DefiniteVolumeEqMass D) : StartVolume D 0 := by
  let _ := D.host.cmStar
  intro W hW
  have he := rank_on_route D D.R.k W hW
  have hx := h W hW.1 (fun τ => by rw [he,hW.2 τ,route_base])
  rw [he] at hx
  rw [hx,Real.exp_zero,mul_one]

theorem approx_of_measures (D : D7) (hv : RT.GenusMassUnderVolume D)
    (hu : RT.MassRatioUnderVolume D) (ht : VolTie D) : ApproxVolumes D := by
  let _ := D.host.cmStar
  have h0 := start_of_definite D (hv ht)
  have h1 := oneStep_of_second D (volumeMass_of_unfolding D (hu ht))
  have hl : Real.exp 0 ≤ Real.exp (commonLoss D) := by
    rw [Real.exp_zero]
    exact le_trans (by norm_num) (commonLoss_ok D)
  refine ⟨fun W hW => (h0 W hW).trans (mul_le_mul_of_nonneg_left hl (D.vol_pos W).le),?_⟩
  intro i hi hu' W hW
  obtain ⟨Z,hZ,hz⟩ := h1 i hi hu' W hW
  exact ⟨Z,hZ,hz.trans (mul_le_mul_of_nonneg_left hl (D.vol_pos W).le)⟩

#print axioms route_with_credit
#print axioms recorded_degree
#print axioms approx_of_measures
end Formalism.MainNotions.StandardLattice
end

noncomputable section
namespace Cyrilumi.BudgetFinal
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk Formalism.MainNotions.flipTwoThree
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta

/-- La réalisation des volumes et la formule du degré sont conservées ensemble. -/
def Recorded (𝒟 : FamClass) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x,
    RealTied (Fm.D x i) ∧ DsigHC (Fm.D x i)

/-- L'autre voie utilise uniquement des inégalités de volume à partir d'un seuil. -/
def Approximated (𝒟 : FamClass) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ApproxVolumes (Fm.D x i)

theorem closed_at_zero (𝒟 : FamClass) (C0 : ℝ)
    (h : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → 𝒟 Fm → RouteInputs Fm) :
    Closed (Ready 𝒟 C0) (fun Fm _ => RouteInputs Fm) := by
  refine ⟨1,one_pos,fun _ he _ => ⟨⟨1,fun _ => 1,fun _ => 1,fun _ => 1⟩,?_⟩⟩
  exact fun Fm _ hc _ => h Fm he hc.1

theorem path_recorded (𝒟 : FamClass) (C0 : ℝ)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (h : Recorded 𝒟) : Closed (Ready 𝒟 C0) (fun Fm _ => RouteInputs Fm) := by
  apply closed_at_zero
  intro eps Fm _ hc
  refine ⟨0,Fm.x1+1, fun x hx i => ?_⟩
  obtain ⟨ht,hd⟩ := h Fm hc x (by linarith) i
  exact route_with_credit _ _ (approx_of_measures _ (hv _) (hu _) (RT.volTie_of_realTied _ ht))
    (recorded_degree _ hd)

theorem path_gaps (𝒟 : FamClass) (C0 : ℝ)
    (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    (h : Approximated 𝒟) : Closed (Ready 𝒟 C0) (fun Fm _ => RouteInputs Fm) := by
  apply closed_at_zero
  intro eps Fm he hc
  obtain ⟨a,ha⟩ := h Fm hc
  obtain ⟨b,hb⟩ := exact_degree_fam hEx hHC Fm he
  refine ⟨0,max a b, fun x hx i => ?_⟩
  exact route_with_credit _ _ (ha x (le_of_max_le_left hx) i) (hb x (le_of_max_le_right hx) i)

structure Remaining (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → DivisionBudget Fm Cabs CH
  rank : Closed 𝒞 fun Fm CH => ChosenE Fm C0 CH → NuFullF Fm ∧ J.MuRank Fm
  gr : Closed 𝒞 fun Fm _ => LinkG Fm
  spec : Closed 𝒞 fun Fm _ => TuSize Fm → LinkS Fm C0
  wall : Closed 𝒞 fun Fm _ => ChosenWall Fm
  ram : Closed 𝒞 fun Fm _ => TuSize Fm → RamRankF Fm
  f5 : Closed 𝒞 fun Fm _ => ConclusionF5 Fm
  f6 : Closed 𝒞 fun Fm _ => ConclusionF6 Fm
  cv : Closed 𝒞 fun Fm _ => Columns Fm
  places : Closed 𝒞 fun Fm _ => TuSize Fm → NuFullF Fm → J.MuRank Fm → LinkG Fm → LinkMu Fm → PlacesF Fm
  losses : Closed 𝒞 fun Fm _ => ∀ Cb, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossesSmallSharesCyrilumi Fm

theorem final_from_path (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : Remaining (Ready 𝒟 C0) Cabs C0)
    (hp : Closed (Ready 𝒟 C0) (fun Fm _ => RouteInputs Fm)) : RiemannHypothesis :=
  rh_of_route 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    ⟨s.number,s.eta,s.irr,s.small,s.division,s.rank,s.gr,s.spec,s.wall,s.ram,
      hp,s.f5,s.f6,s.cv,s.places,s.losses⟩

theorem rh_of_recorded (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : Remaining (Ready 𝒟 C0) Cabs C0)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (h : Recorded 𝒟) : RiemannHypothesis :=
  final_from_path 𝒟 la Cabs C0 hla hCabs hC0 ctx design s (path_recorded 𝒟 C0 hv hu h)

theorem rh_of_gaps (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : Remaining (Ready 𝒟 C0) Cabs C0)
    (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    (h : Approximated 𝒟) : RiemannHypothesis :=
  final_from_path 𝒟 la Cabs C0 hla hCabs hC0 ctx design s (path_gaps 𝒟 C0 hEx hHC h)

#print axioms rh_of_recorded
#print axioms rh_of_gaps
end Cyrilumi.BudgetFinal
end

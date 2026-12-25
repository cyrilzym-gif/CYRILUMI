import CyrilumiRemontee
import CyrilumiGrille

/-!
CYRILUMI · 25 décembre 2026 · H9 au seuil obtenu par la grille
Cyril Szymanski avec ChatGPT et Codex. L'interface de la preuve longue
d'Alpöge et Claude fournit les structures utilisées ci-dessous. L'existence
des données de grille et la borne moyenne font partie des hypothèses.
-/

noncomputable section
namespace Cyrilumi.BudgetFinal
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk Formalism.MainNotions.flipTwoThree
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism.RankGapBounds.WeightedMeanData
open Formalism.LFunctionChainParameters.ThickSetMeanBounds
open Formalism.LFunctionChainParameters.characterSumData
open Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.FrobeniusOrbits Formalism.D5 Finset
open Cyrilumi.Passage Cyrilumi.PhaseV

def GridBudget (P : Origin) {eps : ℝ} (Fm : FamP eps) (Cabs CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0,
    (∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C Cabs) ∧
    (Fm.x1 < x → x ∈ Fm.Win → ∀ M : Mod Fm x,
      ∃ T : M.e.A → ℝ, (∀ t, HasGrid (P Fm x (M.pt t)) (T t)) ∧
      umean (fun t => rankCharge (P Fm x (M.pt t)) (Fm.D x (M.pt t)) (T t)
        (x ^ CH * (Fm.L x M.i0).sc.b)) ≤ 2 * (M.m:ℝ)^2 * (Fm.L x M.i0).sc.b * x^eps)

theorem before_of_grid (P : Origin) (𝒟 : FamClass) (ha : Available P 𝒟)
    {eps : ℝ} (Fm : FamP eps) (hc : 𝒟 Fm) (Cabs CH : ℝ) (hb : GridBudget P Fm Cabs CH) :
    BeforeBudget P Fm Cabs CH := by
  obtain ⟨a,h⟩ := ha Fm hc
  obtain ⟨C,c,hc'⟩ := hb
  refine ⟨C,max a c,fun x hx => ?_⟩
  obtain ⟨hd,hb'⟩ := hc' x (le_of_max_le_right hx)
  refine ⟨hd,fun hx1 hw M => ?_⟩
  obtain ⟨T,ht,hu⟩ := hb' hx1 hw M
  have hr (t : M.e.A) : (P Fm x (M.pt t)).RRFull :=
    (stable (h x (le_of_max_le_left hx) (M.pt t)).1).1.mp (hd (M.pt t)).2.2.2.1
  have hz (t : M.e.A) := clean_of_grid (hr t) (ht t)
  refine ⟨fun t => frame (P Fm x (M.pt t)) + T t,fun t => Or.inr (clean_zero (hr t) (hz t)),?_⟩
  refine le_trans (umean_mono ?_) hu
  intro t
  exact (charge_eq (hr t) (hz t) _ _).le

structure GridInputs (P : Origin) (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → GridBudget P Fm Cabs CH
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

theorem grid_to_prior (P : Origin) (𝒟 : FamClass) (Cabs C0 : ℝ)
    (ha : Available P 𝒟) (s : GridInputs P (Ready 𝒟 C0) Cabs C0) :
    Prior P (Ready 𝒟 C0) Cabs C0 := by
  refine ⟨s.number,s.eta,s.irr,s.small,?_,s.rank,s.gr,s.spec,s.wall,s.ram,
    s.f5,s.f6,s.cv,s.places,s.losses⟩
  obtain ⟨a,ha',rows⟩ := s.division
  refine ⟨a,ha',fun eps he hle => ?_⟩
  obtain ⟨K,hK⟩ := rows eps he hle
  refine ⟨K,fun Fm CH hc hL ht hg hi hd => ?_⟩
  exact before_of_grid P 𝒟 ha Fm hc.1 Cabs CH (hK Fm CH hc hL ht hg hi hd)

theorem rh_of_grid (P : Origin) (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : GridInputs P (Ready 𝒟 C0) Cabs C0)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (ha : Available P 𝒟) : RiemannHypothesis :=
  rh_of_before P 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    (grid_to_prior P 𝒟 Cabs C0 ha s) hv hu ha

#print axioms before_of_grid
#print axioms grid_to_prior
#check rh_of_grid
#print axioms rh_of_grid
end Cyrilumi.BudgetFinal
end
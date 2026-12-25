import CyrilumiPassage
import CyrilumiRealisation

/-!
CYRILUMI · 25 décembre 2026 · H4 et H9 avant la modification des réseaux
Cyril Szymanski avec ChatGPT et Codex. L'interface de la preuve longue
d'Alpöge et Claude fournit les structures utilisées ci-dessous. Le transport
de RealTied est déjà présent dans RealTiedSetDiv, lignes 8 à 10.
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

theorem stable {D E : D7} (he : Adapts D E) :
    (E.RRFull ↔ D.RRFull) ∧ (∀ sc B, Aggregate E sc B ↔ Aggregate D sc B) ∧
    (RealTied D → DsigHC D → RealTied E ∧ DsigHC E) := by
  obtain ⟨N,h,rfl⟩ := he
  refine ⟨Iff.rfl,fun _ _ => Iff.rfl,?_⟩
  intro ht hd
  exact ⟨⟨ht.cdScale,ht.dsig,ht.dsig_all,ht.vol⟩,hd⟩

abbrev Origin := ∀ {eps : ℝ} (Fm : FamP eps) (x : ℝ), Fm.Ix x → D7

def Available (P : Origin) (𝒟 : FamClass) : Prop :=
  ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    Adapts (P Fm x i) (Fm.D x i) ∧ RealTied (P Fm x i) ∧ DsigHC (P Fm x i)

theorem path_before (P : Origin) (𝒟 : FamClass) (C0 : ℝ)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (ha : Available P 𝒟) : Closed (Ready 𝒟 C0) (fun Fm _ => RouteInputs Fm) := by
  apply closed_at_zero
  intro eps Fm _ hc
  obtain ⟨a,h⟩ := ha Fm hc
  refine ⟨0,a,fun x hx i => ?_⟩
  obtain ⟨he,ht,hd⟩ := h x hx i
  obtain ⟨ht',hd'⟩ := (stable he).2.2 ht hd
  exact route_with_credit _ _ (approx_of_measures _ (hv _) (hu _) (RT.volTie_of_realTied _ ht'))
    (recorded_degree _ hd')

def beforeCharge (D E : D7) (w R : ℝ) : ℝ :=
  bill D w + adjustment D E w R

def BeforeBudget (P : Origin) {eps : ℝ} (Fm : FamP eps) (Cabs CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0,
    (∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C Cabs) ∧
    (Fm.x1 < x → x ∈ Fm.Win → ∀ M : Mod Fm x,
      ∃ w : M.e.A → ℝ, (∀ t, w t = x ^ CH * (Fm.L x M.i0).sc.b ∨ bill (P Fm x (M.pt t)) (w t) = 0) ∧
      umean (fun t => beforeCharge (P Fm x (M.pt t)) (Fm.D x (M.pt t)) (w t)
        (x ^ CH * (Fm.L x M.i0).sc.b)) ≤ 2 * (M.m:ℝ)^2 * (Fm.L x M.i0).sc.b * x^eps)

theorem division_before (P : Origin) (𝒟 : FamClass) (ha : Available P 𝒟)
    {eps : ℝ} (Fm : FamP eps) (hc : 𝒟 Fm) (Cabs CH : ℝ) (hb : BeforeBudget P Fm Cabs CH) :
    DivisionBudget Fm Cabs CH := by
  obtain ⟨a,h⟩ := ha Fm hc
  obtain ⟨C,c,hc'⟩ := hb
  refine ⟨C,max a c,fun x hx => ?_⟩
  obtain ⟨hd,hb'⟩ := hc' x (le_of_max_le_right hx)
  refine ⟨hd,fun hx1 hw M => ?_⟩
  obtain ⟨w,_,hw'⟩ := hb' hx1 hw M
  refine le_trans (umean_mono ?_) hw'
  intro t
  have he := (h x (le_of_max_le_left hx) (M.pt t)).1
  have hrr := (stable he).1.mp (hd (M.pt t)).2.2.2.1
  let R := x ^ CH * (Fm.L x M.i0).sc.b
  have hu := (sandwich he hrr (w t) R).2
  change bill (Fm.D x (M.pt t)) R ≤ bill (P Fm x (M.pt t)) (w t) +
    adjustment (P Fm x (M.pt t)) (Fm.D x (M.pt t)) (w t) R
  linarith only [hu]

structure Prior (P : Origin) (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → BeforeBudget P Fm Cabs CH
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

theorem prior_to_remaining (P : Origin) (𝒟 : FamClass) (Cabs C0 : ℝ)
    (ha : Available P 𝒟) (s : Prior P (Ready 𝒟 C0) Cabs C0) :
    Remaining (Ready 𝒟 C0) Cabs C0 := by
  refine ⟨s.number,s.eta,s.irr,s.small,?_,s.rank,s.gr,s.spec,s.wall,s.ram,
    s.f5,s.f6,s.cv,s.places,s.losses⟩
  obtain ⟨a,ha',rows⟩ := s.division
  refine ⟨a,ha',fun eps he hle => ?_⟩
  obtain ⟨K,hK⟩ := rows eps he hle
  refine ⟨K,fun Fm CH hc hL ht hg hi hd => ?_⟩
  exact division_before P 𝒟 ha Fm hc.1 Cabs CH (hK Fm CH hc hL ht hg hi hd)

theorem rh_of_before (P : Origin) (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : Prior P (Ready 𝒟 C0) Cabs C0)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (ha : Available P 𝒟) : RiemannHypothesis :=
  final_from_path 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    (prior_to_remaining P 𝒟 Cabs C0 ha s) (path_before P 𝒟 C0 hv hu ha)

#print axioms stable
#print axioms path_before
#print axioms division_before
#print axioms prior_to_remaining
#check rh_of_before
#print axioms rh_of_before
end Cyrilumi.BudgetFinal
end
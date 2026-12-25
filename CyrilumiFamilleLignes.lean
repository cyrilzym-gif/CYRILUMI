import CyrilumiLignes
import CyrilumiRemontee

/-!
CYRILUMI · 25 décembre 2026 · Moyennes locales et réduction par familles
Cyril Szymanski avec ChatGPT et Codex. L'interface de la preuve longue
d'Alpöge et Claude fournit les structures utilisées ci-dessous. Les
données de blocs, les tests et les bornes sur les familles restent requis.
-/

noncomputable section
namespace Cyrilumi.Passage
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Cyrilumi.QuotientHN Cyrilumi.Variation Cyrilumi.Blocs

def OfferedRows (D E : D7) (R v : ℝ) : Prop :=
  ∃ (V ι : Type) (_ : AddCommGroup V) (_ : Module D.what₂.LL V) (_ : Module (𝓞 D.what₂.LL) V)
    (_ : IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V) (_ : Fintype ι) (_ : DecidableEq ι)
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (A : Submodule (𝓞 D.what₂.LL) V)
    (n h₀ h₁ : ℕ) (u : ℝ)
    (W κ : Type) (_ : AddCommGroup W) (_ : Module D.what₂.LL W) (_ : Module (𝓞 D.what₂.LL) W)
    (_ : IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL W) (_ : Fintype κ) (_ : DecidableEq κ)
    (k : InfinitePlace D.what₂.LL → ℝ)
    (c : Basis κ D.what₂.LL W) (Y : InfinitePlace D.what₂.LL → Matrix κ κ ℂ)
    (m : ℕ) (B : Fin m → Submodule (𝓞 D.what₂.LL) W)
    (g : Fin m → V →ₗ[D.what₂.LL] W)
    (z : Fin m → W →ₗ[D.what₂.LL] D.what₂.LL)
    (p : Fin m → ℝ),
    (∀ v, IsUnit (X v).det) ∧ A.FG ∧
    Rows D.div.RR.b D.div.RR.X b X D.div.RR.L A n h₀ h₁ ∧
    (∀ v, 0 < k v) ∧ (∀ v, IsUnit (Y v).det) ∧ (∀ j, (B j).FG) ∧
    (∀ j, A.map ((g j).restrictScalars (𝓞 D.what₂.LL)) ≤ B j) ∧
    (∀ j, muMaxDef c Y (B j) + htMap b (kFrame k X) c Y (g j) ≤ p j) ∧
    (∀ x ∈ Submodule.span D.what₂.LL (A : Set V), (∀ j, z j (g j x) = 0) → x = 0) ∧
    envelope p (coeff D n) (Cyrilumi.Variation.share (profile D) (frame E - R))
      (frame E + Cyrilumi.Blocs.loss h₀ h₁ - kMean k - R) u ≤ v

set_option maxHeartbeats 6000000 in
theorem rows_bound {D E : D7} (he : Adapts D E) (hr : D.RRFull)
    {R v : ℝ} (ho : OfferedRows D E R v) : bill E R ≤ v := by
  obtain ⟨V,ι,av,mkv,mov,twv,fi,di,b,X,A,n,h₀,h₁,u,W,κ,aw,mkw,mow,tww,fk,dk,
    k,c,Y,m,B,g,z,p,hX,hA,rows,hk,hY,hB,hg,hp,hi,hv⟩ := ho
  exact (rows_envelope D hr b X A hX hA n h₀ h₁ rows E he R u
    k hk c Y hY B hB g z p hg hp hi).trans hv

open Formalism.LFunctionChainParameters.MatrixLatticeEstimates

/-- Pour cette application de la coupure complète, les quatre majorations
doivent valoir sur tous les mots de rang positif. -/
theorem four_mean (E : D7) (κ W : ℝ)
    (ht : 0 < Rsum E.div.Nu)
    (hb : ∀ i, 0 < (E.div.Nu i).rank → ∃ a g e : ℝ,
      (E.div.Nu i).mu ≤ a + g + e ∧ a ≤ W ∧ g ≤ W ∧ e ≤ W ∧ -E.div.h i - κ ≤ W) :
    frame E ≤ κ + 4*W := by
  have hp : (0:ℝ) < (Rsum E.div.Nu : ℝ) := by exact_mod_cast ht
  unfold frame sFrame
  rw [div_le_iff₀ hp, mul_comm]
  unfold Rsum dU
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hz : (E.div.Nu i).rank = 0
  · simp [hz]
  obtain ⟨a,g,e,h,ha,hg,he,hh⟩ := hb i (Nat.pos_of_ne_zero hz)
  exact mul_le_mul_of_nonneg_left (by linarith only [h,ha,hg,he,hh]) (Nat.cast_nonneg _)

/-- Après rows_grid_cap, si les quatre composantes sources et la grille
coûtent au plus W chacune, le décalage résiduel tient dans le budget
dès que les deux ordres ont chacun un logarithme au plus 4b. -/
theorem five_budget (E : D7) (κ W H b R y : ℝ) (m h₀ h₁ : ℕ)
    (hm : 2 ≤ m) (hb : 0 ≤ b) (hy : 1 ≤ y) (hH : H ≤ W) (hR : 5*W ≤ R)
    (h0 : 0 < h₀) (h1 : 0 < h₁)
    (hg0 : Real.log (h₀:ℝ) ≤ 4*b) (hg1 : Real.log (h₁:ℝ) ≤ 4*b)
    (hmean : frame E ≤ κ + 4*W)
    (hcap : bill E R ≤ max (frame E + (H - κ + Cyrilumi.Blocs.loss h₀ h₁) - R) 0) :
    bill E R ≤ 2*(m:ℝ)^2*b*y := by
  have hc : Cyrilumi.Blocs.loss h₀ h₁ ≤ 8*b := by
    unfold Cyrilumi.Blocs.loss
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith only [hg0,hg1]
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : 8 ≤ 2*(m:ℝ)^2 := by nlinarith only [hm']
  have hl : bill E R ≤ 8*b :=
    hcap.trans (max_le (by linarith only [hmean,hH,hR,hc]) (by positivity))
  exact hl.trans ((mul_le_mul_of_nonneg_right hm2 hb).trans
    (le_mul_of_one_le_right (by positivity) hy))

#print axioms four_mean
#print axioms five_budget
#print axioms rows_bound
end Cyrilumi.Passage
end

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

def RowsBudget (P : Origin) {eps : ℝ} (Fm : FamP eps) (Cabs CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0,
    (∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C Cabs) ∧
    (Fm.x1 < x → x ∈ Fm.Win → ∀ M : Mod Fm x,
      ∃ v : M.e.A → ℝ, (∀ t, OfferedRows (P Fm x (M.pt t)) (Fm.D x (M.pt t))
        (x ^ CH * (Fm.L x M.i0).sc.b) (v t)) ∧
      umean v ≤ 2 * (M.m:ℝ)^2 * (Fm.L x M.i0).sc.b * x^eps)

theorem division_of_rows (P : Origin) (𝒟 : FamClass) (ha : Available P 𝒟)
    {eps : ℝ} (Fm : FamP eps) (hc : 𝒟 Fm) (Cabs CH : ℝ) (hb : RowsBudget P Fm Cabs CH) :
    DivisionBudget Fm Cabs CH := by
  obtain ⟨a,h⟩ := ha Fm hc
  obtain ⟨C,c,hc'⟩ := hb
  refine ⟨C,max a c,fun x hx => ?_⟩
  obtain ⟨hd,hb'⟩ := hc' x (le_of_max_le_right hx)
  refine ⟨hd,fun hx1 hw M => ?_⟩
  obtain ⟨v,hv,hu⟩ := hb' hx1 hw M
  refine le_trans (umean_mono ?_) hu
  intro t
  have he := (h x (le_of_max_le_left hx) (M.pt t)).1
  have hrr := (stable he).1.mp (hd (M.pt t)).2.2.2.1
  exact rows_bound he hrr (hv t)

structure RowsInputs (P : Origin) (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
  number : Closed 𝒞 fun Fm _ => LinkN Fm
  eta : Closed 𝒞 fun Fm _ => LinkEta Fm
  irr : Closed 𝒞 fun Fm _ => LinkIRR Fm
  small : Closed 𝒞 fun Fm _ => SmallLevelRankEq Fm
  division : Closed 𝒞 fun Fm CH => TuSize Fm → DGamSize Fm → LinkEta Fm →
    DIVinN Fm → RowsBudget P Fm Cabs CH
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

theorem rows_to_remaining (P : Origin) (𝒟 : FamClass) (Cabs C0 : ℝ)
    (ha : Available P 𝒟) (s : RowsInputs P (Ready 𝒟 C0) Cabs C0) :
    Remaining (Ready 𝒟 C0) Cabs C0 := by
  refine ⟨s.number,s.eta,s.irr,s.small,?_,s.rank,s.gr,s.spec,s.wall,s.ram,
    s.f5,s.f6,s.cv,s.places,s.losses⟩
  obtain ⟨a,ha',rows⟩ := s.division
  refine ⟨a,ha',fun eps he hle => ?_⟩
  obtain ⟨K,hK⟩ := rows eps he hle
  refine ⟨K,fun Fm CH hc hL ht hg hi hd => ?_⟩
  exact division_of_rows P 𝒟 ha Fm hc.1 Cabs CH (hK Fm CH hc hL ht hg hi hd)

theorem rh_of_rows (P : Origin) (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : RowsInputs P (Ready 𝒟 C0) Cabs C0)
    (hv : ∀ D, RT.GenusMassUnderVolume D) (hu : ∀ D, RT.MassRatioUnderVolume D)
    (ha : Available P 𝒟) : RiemannHypothesis :=
  final_from_path 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    (rows_to_remaining P 𝒟 Cabs C0 ha s) (path_before P 𝒟 C0 hv hu ha)

#print axioms division_of_rows
#print axioms rows_to_remaining
#check rh_of_rows
#print axioms rh_of_rows
end Cyrilumi.BudgetFinal
end

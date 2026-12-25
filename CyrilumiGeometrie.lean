import Agregat
import CyrilumiDescente

/-!
CYRILUMI · 25 décembre 2026 · Descente sur les signatures
Cyril Szymanski avec ChatGPT et Codex.
Le module Agregat, adapté localement de la preuve longue d'Alpöge et Claude,
est requis. Les comparaisons de volumes et les degrés restent des hypothèses.
-/

noncomputable section
namespace Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset

/-- De (p,q) on descend d'abord à (p,0), puis à (k,0). -/
def route (D : D7) (i : ℕ) : ℕ × ℕ := (min i (pY D), i - pY D)

def onRoute (D : D7) (i : ℕ) : (letI := D.host.cmStar; HSpace D.host.E → Prop) :=
  letI := D.host.cmStar
  fun W => W.SigOK ∧ ∀ τ, W.sig τ = route D i

theorem route_base (D : D7) : route D D.R.k = (D.R.k,0) := by
  unfold route pY Ranks.sigY0
  simp

theorem route_top (D : D7) : letI := D.host.cmStar; onRoute D D.R.r (D.sp.Y 0) := by
  let _ := D.host.cmStar
  refine ⟨D.sp.Y_sig 0, fun τ => ?_⟩
  rw [D.sp.baseSpace_signature_eq]
  have hs : D.R.sigY0.1 + D.R.sigY0.2 = D.R.r := by
    have := D.R.rS_two
    have := D.R.r_eq
    simp only [Ranks.sigY0]
    omega
  unfold route pY
  apply Prod.ext <;> simp only <;> omega

theorem rank_on_route (D : D7) (i : ℕ) :
    letI := D.host.cmStar
    ∀ W, onRoute D i W → W.rank = i := by
  let _ := D.host.cmStar
  intro W h
  let τ : D.host.E →+* ℂ := Classical.choice (inferInstance : Nonempty (D.host.E →+* ℂ))
  have hs := h.1 τ
  rw [h.2 τ] at hs
  obtain ⟨e,_⟩ := hs
  have hh : (route D i).1 + (route D i).2 = i := by
    change min i (pY D) + (i - pY D) = i
    omega
  let eqv : Fin W.rank ≃ Fin i := (e.trans finSumFinEquiv).trans (finCongr hh)
  exact (Fintype.card_fin W.rank).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_fin i))

def StartVolume (D : D7) (b : ℝ) : Prop :=
  letI := D.host.cmStar
  ∀ W, onRoute D D.R.k W → massI D D.R.k ≤ D.vol W * Real.exp b

def OneStep (D : D7) (e : ℕ → ℝ) : Prop :=
  letI := D.host.cmStar
  ∀ i, D.R.k < i → i ≤ D.R.r → ∀ W, onRoute D i W →
    ∃ Z, onRoute D (i-1) Z ∧ D.vol Z * ratioH D i ≤ D.vol W * Real.exp (e i)

theorem oneStep_of_second (D : D7) (h : Conclusion2 D) : OneStep D (fun _ => 0) := by
  let _ := D.host.cmStar
  intro i hi _ W hW
  have he := rank_on_route D i W hW
  let s := decide (i ≤ pY D)
  have hc : if s then 1 ≤ (route D i).1 else 1 ≤ (route D i).2 := by
    unfold s route
    simp only [decide_eq_true_eq]
    split <;> omega
  obtain ⟨_,_,Z,_,_,_,hz,hs,hv⟩ := h W (route D i).1 (route D i).2 hW.1 hW.2
    (by have := D.R.k_ge; omega) s hc
  refine ⟨Z,⟨hz,fun τ => ?_⟩,?_⟩
  · rw [hs τ]
    unfold s route
    simp only [decide_eq_true_eq]
    split <;> apply Prod.ext <;> simp only <;> omega
  · rw [he,mass_ratio_eq,div_eq_iff (D.vol_pos Z).ne'] at hv
    rw [Real.exp_zero,mul_one,hv,mul_comm]

theorem volume_via_route (D : D7) (b : ℝ) (e : ℕ → ℝ) (hv : 0 < D.host.v)
    (h0 : StartVolume D b) (h : OneStep D e) :
    referenceMass D ≤ volY0 D * Real.exp (b + ∑ i ∈ Ico (D.R.k+1) (D.R.r+1), e i) := by
  let _ := D.host.cmStar
  have hk := D.R.k_ge
  have hm := D.R.two_le_m
  have hr := rank_eq_sum D
  unfold referenceMass
  rw [← hr]
  exact Cyrilumi.Descente.descend (onRoute D) D.vol (ratioH D) e (massI D D.R.k) b
    D.R.k D.R.r (by omega) (fun i hi _ => (mass_ratio_pos D hv i (by omega)).le)
    h0 h (D.sp.Y 0) (route_top D)

def DegreeLoss (D : D7) (t : ℝ) : Prop :=
  (2/3 : ℝ)^D.R.f * ∏ ρ, dimV (rowLam D ρ) ≤ (∏ ρ, D.dsig ρ) * Real.exp t

def RouteInput (D : D7) (sc : Scale) (B : ℝ) : Prop :=
  ∃ (b t : ℝ) (e : ℕ → ℝ), StartVolume D b ∧ OneStep D e ∧ DegreeLoss D t ∧
    b + (∑ i ∈ Ico (D.R.k+1) (D.R.r+1), e i) + t ≤
      ((D.R.f : ℝ) * D.R.k) * (B * scaleError D sc)

theorem aggregate_via_route (D : D7) (sc : Scale) (B : ℝ) (hv : 0 < D.host.v)
    (h : RouteInput D sc B) : Aggregate D sc B := by
  let _ := D.host.cmStar
  obtain ⟨b,t,e,h0,h1,ht,hE⟩ := h
  have hI : 0 ≤ idxSig D (D.host.g 0) (D.host.g 1) := by
    unfold idxSig idxRowLoc idxLoc
    positivity
  have ha : 0 ≤ referenceMass D := by
    unfold referenceMass
    refine mul_nonneg ?_ (Finset.prod_nonneg fun i hi => (mass_ratio_pos D hv i ?_).le)
    · classical
      unfold massI Formalism.HermitianLatticesTheory.mass
      split
      · exact Finset.sum_nonneg fun _ _ => by positivity
      · exact le_rfl
    · have := D.R.k_ge
      have := (Finset.mem_Ico.1 hi).1
      omega
  have hw : 0 ≤ ∏ ρ, D.dsig ρ := Finset.prod_nonneg fun ρ _ => (D.dsig_pos ρ).le
  have hy : 0 ≤ volY0 D := (D.vol_pos _).le
  unfold DegreeLoss at ht
  have hfin := Cyrilumi.Descente.combine _ _ _ _ _ _ _ _ hy hw hI
    (volume_via_route D b e hv h0 h1) ht ha hE
  unfold Aggregate adjusted DstarD DstarP
  convert hfin using 1
  ring

#print axioms oneStep_of_second
#print axioms volume_via_route
#print axioms aggregate_via_route
end Formalism.MainNotions.StandardLattice
end

noncomputable section
namespace Cyrilumi.BudgetFinal
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk Formalism.MainNotions.flipTwoThree
open Formalism.MainNotions.StandardLattice

def RouteInputs {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∃ B x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RouteInput (Fm.D x i) (Fm.L x i).sc B

theorem aggregate_from_route {eps : ℝ} (Fm : FamP eps)
    (inputs : RouteInputs Fm) : AggregateInputs Fm := by
  obtain ⟨B,x0,hx0⟩ := inputs
  refine ⟨B,max x0 (max 3 (Fm.x1+1)),fun x hx i => ?_⟩
  have hx3 := le_of_max_le_left (le_of_max_le_right hx)
  have hx1 : Fm.x1 < x := by have := le_of_max_le_right (le_of_max_le_right hx);linarith
  have hv := (GlobalTheoryTheory.JDB.dataB_fam Fm x hx3 hx1 i).1
  exact aggregate_via_route _ _ _ (Real.pi_pos.trans_le hv) (hx0 x (le_of_max_le_left hx) i)

theorem route_closed (𝒞 : FamClass) (hm : Closed 𝒞 fun Fm _ => RouteInputs Fm) :
    Closed 𝒞 (fun Fm _ => AggregateInputs Fm) := by
  obtain ⟨a,ha,rows⟩ := hm
  refine ⟨a,ha,fun eps he hle => ?_⟩
  obtain ⟨K,hK⟩ := rows eps he hle
  exact ⟨K,fun Fm CH hc hL => aggregate_from_route Fm (hK Fm CH hc hL)⟩

structure RouteEstimates (𝒞 : FamClass) (Cabs C0 : ℝ) : Prop where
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
  path : Closed 𝒞 fun Fm _ => RouteInputs Fm
  f5 : Closed 𝒞 fun Fm _ => ConclusionF5 Fm
  f6 : Closed 𝒞 fun Fm _ => ConclusionF6 Fm
  cv : Closed 𝒞 fun Fm _ => Columns Fm
  places : Closed 𝒞 fun Fm _ => TuSize Fm → NuFullF Fm → J.MuRank Fm → LinkG Fm → LinkMu Fm → PlacesF Fm
  losses : Closed 𝒞 fun Fm _ => ∀ Cb, 0 < Cb → ChosenTT Fm → ChosenBad Fm Cb → LinkG Fm → LossesSmallSharesCyrilumi Fm




theorem rh_of_route (𝒟 : FamClass) (la Cabs C0 : ℝ)
    (hla : 1 < la) (hCabs : 0 ≤ Cabs) (hC0 : 3 ≤ C0)
    (ctx : contextOne 𝒟 la) (design : DesignExists 𝒟 C0)
    (s : RouteEstimates (Ready 𝒟 C0) Cabs C0) : RiemannHypothesis :=
  rh_of_aggregate 𝒟 la Cabs C0 hla hCabs hC0 ctx design
    ⟨s.number,s.eta,s.irr,s.small,s.division,s.rank,s.gr,s.spec,s.wall,s.ram,
      route_closed _ s.path,s.f5,s.f6,s.cv,s.places,s.losses⟩

#print axioms aggregate_from_route
#print axioms rh_of_route
end Cyrilumi.BudgetFinal
end


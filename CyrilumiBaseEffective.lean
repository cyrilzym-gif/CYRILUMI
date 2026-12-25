import AmontBase
import CyrilumiGrilleMarge
import CyrilumiMarge

/-!
CYRILUMI · Grille sur le réseau de base d'IndefSide
Cyril Szymanski avec ChatGPT et Codex. Les constructions de réseau,
leurs hypothèses et leurs notations proviennent de la formalisation
Alpöge et Claude, ab0b7522. Le réseau auxiliaire, l'injection et ses
estimations restent des données à justifier.
-/
open Module NumberField Formalism.HN Formalism.BasicNotions
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.HermitianLatticesTheory (realize)
open Cyrilumi.QuotientHN Cyrilumi.Blocs Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.AmontBase

variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs} (S : IndefSide Df N)
local notation "b₀" => Pi.basisFun K (Fin S.D)
local notation "φ₀" => realize b₀ S.XE
local notation "g₀" => slopeNormalisingConstant K

theorem side_full (hG : LatticeGlue) (wf : Df.WF) :
    S.RR.FG ∧ Submodule.span K (S.RR : Set (Fin S.D → K)) = ⊤ ∧
    0 < rDim φ₀ S.RR := by
  have hr := (S.toIndefRows.RR_spec hG wf).1
  refine ⟨hr.fg, hr.span_eq_top, ?_⟩
  have hd : 0 < S.D := S.toIndefRows.D_pos
  unfold rDim
  rw [(place_lattice_structure _ _ _ b₀ S.XE S.frames.1 S.RR hr.fg).2.1]
  unfold rkK
  rw [hr.span_eq_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  exact_mod_cast Nat.mul_pos (Module.finrank_pos : 0 < finrank ℚ K) hd

theorem side_grid (hG : LatticeGlue) (wf : Df.WF)
    {W ι : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] [Fintype ι] [DecidableEq ι]
    (c : Basis ι K W) (Y : InfinitePlace K → Matrix ι ι ℂ)
    (hY : ∀ v, IsUnit (Y v).det)
    (B : Submodule (𝓞 K) W) (hB : B.FG) (f : (Fin S.D → K) →ₗ[K] W)
    (hmap : S.RR.map (f.restrictScalars (𝓞 K)) ≤ B) (hi : Function.Injective f)
    (EM IP U G D a q T η Λ : ℝ) (hu : U ≤ EM)
    (hf : htMap b₀ (kFrame S.κ S.XE) c Y f ≤ IP)
    (ha : a ≤ G) (hq : q ≤ D/2) (hc : muMaxDef c Y B ≤ U + 2*(a+q))
    (hη : 0 ≤ η) (ht : EM + IP + 2*(G + D/2) ≤ T+η)
    (hs : η ≤ 24*Λ ∨ η *
      (dimCut φ₀ S.RR g₀ (T-kMean S.κ) / rDim φ₀ S.RR) ≤ 24*Λ) :
    avgExcess φ₀ S.RR g₀ (T-kMean S.κ) ≤ 24*Λ := by
  obtain ⟨hA,_,hr⟩ := side_full S hG wf
  have hk : ∀ v, 0 < S.κ v := S.l1c.2.2.1
  have h := grid_with_slack b₀ S.XE S.RR S.κ S.frames.1 hA hk c Y hY hr B hB f hmap hi
    EM IP U G D a q T η hu hf ha hq hc hη ht
  rcases hs with he | he
  · exact h.2.trans he
  · exact h.1.trans he

#print axioms side_full
#print axioms side_grid
end Cyrilumi.AmontBase
end

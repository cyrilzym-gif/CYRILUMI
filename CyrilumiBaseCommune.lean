import CyrilumiCoutCommun
import CyrilumiEchelleCommune
import CyrilumiBlocCommun

/-!
CYRILUMI · Des blocs communs au contrôle d'un point de la famille
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les interfaces Prov, LevelLink et IndefRows viennent de la formalisation
Alpöge et Claude, ab0b7522. Les données de comparaison de blocs restent
à réaliser. Le même P est employé pour tous les mots du point.
-/
open Cyrilumi.Cosets
noncomputable section
namespace Cyrilumi.Cotes.Representations
open NumberField
open Formalism.HermitianLatticesTheory (normAt)
open Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.PrimeDegreeVariant (Prov GoodSet adm3_alt LocalMultiplicityFactor
  LevelRatioBound latticeChain_succ_of_partial frg nbar nbar_pos card_tie)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.HermitianLatticesTheory (majAt)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.Blocs Cyrilumi.QuotientHN
open scoped Matrix

open Cyrilumi.TypesLocaux Cyrilumi.Doubles


open Cyrilumi.BlocsEntiers Cyrilumi.Portee

/-- On fixe toute la capacité de transfert fournie par SizeG.
L'énoncé ne demande ni majoration des deux premiers ni plafond d'excès. -/
def Aligned {D : D7} (L : SizeData₂ D) (t C e : ℝ) : Prop :=
  SixPieces L C e ∧
  ∃ (Bs : DefBase D.what₂.LL) (Df : DefSide Bs) (N : IndefNum Bs) (P : IndefSide Df N),
    Df.WF ∧ ClassMaps D P (3 * L.sc.b ^ 8) (lam0 D) ∧
    ∀ j, jointCost P t + 1 + lam0 D ≤ limitAt L C e j

theorem capacity_one {D : D7} (L : SizeData₂ D) : 1 ≤ 3 * L.sc.b ^ 8 := by
  have hb : 1 ≤ L.sc.b :=
    Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans L.sc.one_lt_alt.le) _)
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hb)

attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype

section Coordinates
variable {D : D7} {X : BaseLevelRowSide D}
    {Bs : DefBase D.what₂.LL} {Df Dt : DefSide Bs} {N : IndefNum Bs} {P : IndefSide Df N}
    {Z ξ : Type} [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]

local notation "K₀" => D.what₂.LL
local notation "G₀" => G0g D.nd

set_option maxHeartbeats 16000000 in
theorem aligned_of_blocks (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (L : SizeData₂ D) (hG : SizeG L) (t C e : ℝ) (six : SixPieces L C e)
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ)
    (ρ : Representation K₀ G₀ Z) (hgood : eGood Y.T.tau ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin P.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨Y.P0.H, Y.P0.chi⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin P.D)) P.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.P0.H : ℝ)) U) v (J x) (J y))
    (R : IndefRows Dt) (φ : (Fin R.D → K₀) ≃ₗ[K₀] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 K₀)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → K₀) →ₗ[K₀] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.Ps.H : ℝ)) U) v (J₁ x) (J₁ y))

    (wf : Df.WF) (level : LevelLink P.toIndefData R.toIndefData)
    (blocks : ∀ a, (a,a) ∈ pairs P.toIndefData R.toIndefData →
      Shared ρ Y.P0.H Y.P0.chi Y.Ps.H Y.Ps.chi J J₁
        (localLat P.toIndefData a) (localLat R.toIndefData a))
    (words : ∀ j, ∃ s ≤ t, jointCost P s + 1 + lam0 D ≤ limitAt L C e j) :
    Aligned L t C e := by
  refine ⟨six,Bs,Df,N,P,wf,?_,?_⟩
  · have all := shared_diagonal (A := P.toIndefData) (D := R.toIndefData)
      (fun w => congrFun level.1 w) blocks
    exact class_maps_of_types Y labs fac L hG _ (capacity_one L) le_rfl u U ρ hgood
      hU hun J hj hr0 hm0 R.toIndefData φ hlat hmetric J₁ hj1 hr1 hm1 R.h0 (shared_pairs all)
  · intro j
    obtain ⟨s,hst,hs⟩ := words j
    exact (add_le_add (add_le_add (joint_antitone (P := P) wf hst) le_rfl) le_rfl).trans hs
end Coordinates

/-- Le plafond d'un seul mot suffit à payer la réserve, tandis que le
prix doit demeurer admissible pour tous les mots. -/
theorem aligned_passage {D : D7} {L : SizeData₂ D} {t C e : ℝ} (h : Aligned L t C e)
    (hprice : ∃ j, t + limitAt L C e j ≤ 3 * L.sc.b ^ 8) :
    ∃ H p : ℝ, 0 ≤ H ∧ PassageAt D t H p ∧ ∀ j, p ≤ limitAt L C e j := by
  obtain ⟨six, Bs, Df, N, P, wf, maps, words⟩ := h
  obtain ⟨j,hj⟩ := hprice
  have h0 : 0 ≤ lam0 D := Real.log_natCast_nonneg _
  have room : t + jointCost P t ≤ 3 * L.sc.b ^ 8 := by
    linarith only [words j,h0,hj]
  obtain ⟨hn,hp⟩ := passage_joint_cost (P := P) wf six.2.2.2.1 maps (capacity_one L) room
  exact ⟨_,_,hn,hp,words⟩

#print axioms capacity_one
#print axioms aligned_of_blocks
#print axioms aligned_passage
end Cyrilumi.Cotes.Representations
end

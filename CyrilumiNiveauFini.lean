import CyrilumiTestsIndice
import CyrilumiRaccordClasses

/-!
CYRILUMI · Des tests finis à ClassMaps pour le groupe de niveau
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
Les notations viennent de la formalisation Alpöge et Claude, ab0b7522.
La conclusion vaut au point fixé, sous les hypothèses indiquées.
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

attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype

section Coordinates
variable {D : D7} {X : BaseLevelRowSide D}
    {Bs : DefBase D.what₂.LL} {Df Dt : DefSide Bs} {N : IndefNum Bs} {P : IndefSide Df N}
    {Z ξ : Type} [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]

local notation "K₀" => D.what₂.LL
local notation "G₀" => G0g D.nd

set_option maxHeartbeats 16000000 in
theorem class_maps_of_finite (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (L : SizeData₂ D) (hG : SizeG L) (q : ℝ) (hq : 1 ≤ q) (hroom : q ≤ 3 * L.sc.b ^ 8)
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ)
    (ρ : Representation K₀ G₀ Z) (hgood : eGood Y.T.tau ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin P.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨Y.P0.H, Y.P0.chi⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin P.D)) P.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.P0.H : ℝ)) U) v (J x) (J y))
    (R : IndefData Dt) (φ : (Fin R.D → K₀) ≃ₗ[K₀] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 K₀)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → K₀) →ₗ[K₀] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.Ps.H : ℝ)) U) v (J₁ x) (J₁ y))
    (hB : R.H0)
    (S : Finset G₀) (cover : ∀ g : G₀, ∃ d ∈ S, ∃ (h : Y.Ps.H) (k : Y.P0.H),
      g = (h:G₀)*d*(k:G₀))
    (T : Bs.Tup → Finset (Fin P.D → K₀))
    (span : ∀ t, Submodule.span (𝓞 K₀) (T t : Set (Fin P.D → K₀)) = localLat P.toIndefData t)
    (test : ∀ p ∈ pairs P.toIndefData R, ∀ d ∈ S,
      (∀ (h : Y.Ps.H) (k : Y.P0.H), (h:G₀)*d = d*(k:G₀) →
        ((Y.Ps.chi h : K₀ˣ) : K₀) = ((Y.P0.chi k : K₀ˣ) : K₀)) →
      ∀ x ∈ T p.1, ∃ y ∈ localLat R p.2,
        J₁ y = (width Y.Ps.H Y.P0.H d : K₀) • epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩ (ρ d (J x))) :
    ClassMaps D P q (lam0 D) := by
  refine class_maps_of_types Y labs fac L hG q hq hroom u U ρ hgood hU hun
    J hj hr0 hm0 R φ hlat hmetric J₁ hj1 hr1 hm1 hB ?_
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
  obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
  rw [Integral.epOp_eq_epP ρ Y.P0.H Y.P0.chi χ₀ hχ₀] at hr0
  rw [Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at test ⊢
  apply (finite_width_iff ρ Y.P0.H χ₀ Y.Ps.H χ P.toIndefData R J J₁ hr0.le S cover T span).mpr
  intro p hp d hd hc
  apply test p hp d hd
  intro h k he
  rw [← hχ h,← hχ₀ k]
  exact hc h k he

end Coordinates
#print axioms class_maps_of_finite
end Cyrilumi.Cotes.Representations
end

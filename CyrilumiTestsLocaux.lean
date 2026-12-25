import CyrilumiTypesLocaux

/-!
CYRILUMI · Des tests finis par types aux données de passage
Cyril Szymanski avec ChatGPT et Codex. Interfaces d'Alpöge et Claude, ab0b7522.
La preuve garde les deux signaux de niveau et les identifications de métrique.
Le sous-module auxiliaire est construit à partir des orbites.
-/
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
/-- Les trois choix fixés par D sont le nombre moyen de copies, le taux
de dispersion et le logarithme du cardinal du groupe. Les données de
représentation et le transport du réseau de coordonnées restent explicites. -/
theorem orbit_maps_of_types (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (q Q : ℝ) (hq : 1 ≤ q) (hroom : q ≤ Q)
    (hg : 24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ))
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
        J₁ y = (Nat.card Y.Ps.H : K₀) • epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩ (ρ d (J x))) :
    OrbitMaps D P q (lam0 D) := by
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
  obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
  have hr0' := hr0
  have hr1' := hr1
  rw [Integral.epOp_eq_epP ρ Y.P0.H Y.P0.chi χ₀ hχ₀] at hr0'
  rw [Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at hr1' test
  have horb := glued_orbits ρ Y.P0.H χ₀ Y.Ps.H χ P.toIndefData R P.h0 hB J J₁
    (Nat.card Y.Ps.H : K₀) hr0'.le hj1 hr1'.ge S cover T span (by
      intro p hp d hd hc
      apply test p hp d hd
      intro h k he
      rw [← hχ h,← hχ₀ k]
      exact hc h k he)
  rw [← Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at horb
  obtain ⟨M,hst,hsub,havg⟩ := (stable_iff ρ P.RR R.RR J J₁
    (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩) (Nat.card Y.Ps.H : K₀)).mp horb
  exact orbit_maps_of_levels Y labs fac q Q hq hroom hg u U M ρ hgood hU hun hst
    J hj hr0 hsub hm0 R φ hlat hmetric J₁ hj1 hr1 hm1 havg
end Coordinates
#print axioms orbit_maps_of_types
end Cyrilumi.Cotes.Representations
end

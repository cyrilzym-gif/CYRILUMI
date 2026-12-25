import CyrilumiReleves
import CyrilumiDivisionClasses
import CyrilumiTaillePremiers

/-!
CYRILUMI · Des images de réseaux relevés à la division
Cyril Szymanski avec ChatGPT et Codex. Interfaces d'Alpöge et Claude, ab0b7522.
La preuve accepte des multiplicateurs qui dépendent du translaté. Le
sous-module avant projection peut être choisi séparément pour chaque paire.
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

section Local
variable {K Z G : Type} [Field K] [NumberField K] [StarRing K] [Group G] [Fintype G]
    [AddCommGroup Z] [Module K Z] {Bs : DefBase K} {Df Dt : DefSide Bs}

set_option maxHeartbeats 6000000 in
theorem glued_classes (ρ : Representation K G Z)
    (H₀ : Subgroup G) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : IndefData Df) (B : IndefData Dt) (ha : A.H0) (hb : B.H0)
    (J : (Fin A.D → K) →ₗ[K] Z) (I : (Fin B.D → K) →ₗ[K] Z)
    (hi : Function.Injective I) (hI : LinearMap.range (epP H χ ρ) ≤ LinearMap.range I)
    (up : ∀ p ∈ pairs A B, ∀ g x, x ∈ localLat A p.1 → ∃ y ∈ localLat B p.2,
      I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) :
    ∀ g x, x ∈ A.RR → ∃ y ∈ B.RR, I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x)) := by
  intro g x hx
  let a := (width H H₀ g : K)
  obtain ⟨u,hu⟩ := hI (show epP H χ ρ (ρ g (J x)) ∈ LinearMap.range (epP H χ ρ) from ⟨_,rfl⟩)
  refine ⟨a • u,(glue_iff (fun w => localLat B (B.μ w)) _).mpr ?_,by rw [map_smul,hu]⟩
  intro w
  obtain ⟨c,hc,hx'⟩ := (glue_iff (fun v => localLat A (A.μ v)) x).mp hx w
  obtain ⟨v,hv,he⟩ := up _ (mem_pairs A B ha hb w) g _ hx'
  change I v = a • epP H χ ρ (ρ g (J (c • x))) at he
  have eq : c • (a • u) = v := by
    apply hi
    rw [map_smul,map_smul,hu,he,map_smul,map_smul,map_smul,smul_comm c a]
  exact ⟨c,hc,eq.symm ▸ hv⟩

end Local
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
theorem class_maps_of_types (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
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
    (up : ∀ p ∈ pairs P.toIndefData R, ∀ g : G₀, ∀ x ∈ localLat P.toIndefData p.1,
      ∃ y ∈ localLat R p.2, J₁ y =
        (width Y.Ps.H Y.P0.H g : K₀) • epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩ (ρ g (J x))) :
    ClassMaps D P q (lam0 D) := by
  obtain ⟨lev,hd,hδ⟩ := scale_and_levels D hq (prime_budget_of_sizeG hG hroom)
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
  obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
  obtain ⟨hm, hnear⟩ := multiplicities Y labs fac lev χ₀ χ hχ₀ hχ
  rw [Integral.epOp_eq_epP ρ Y.P0.H Y.P0.chi χ₀ hχ₀] at hr0
  rw [Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at hr1 up
  have hs0 := from_embedding (Pi.basisFun K₀ (Fin P.D)) P.XE u U hU J
    (Nat.card Y.P0.H) Nat.card_pos hm0
  have havg := glued_classes ρ Y.P0.H Y.Ps.H χ P.toIndefData R P.h0 hB J J₁ hj1 hr1.ge up
  let I := J₁ ∘ₗ φ.symm.toLinearMap
  have hI (x : Fin R.D → K₀) : I (φ x) = J₁ x := by
    change J₁ (φ.symm (φ x)) = J₁ x
    rw [φ.symm_apply_apply]
  have hi : Function.Injective I := hj1.comp φ.symm.injective
  have h1 : LinearMap.range I = LinearMap.range (epP Y.Ps.H χ ρ) := by
    rw [← hr1]
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨φ.symm y,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨φ x,hI x⟩
  have hs1 := from_embedding D.div.RR.b D.div.RR.X u U hU I (Nat.card Y.Ps.H)
    Nat.card_pos (by
      intro v a b
      obtain ⟨x,rfl⟩ := φ.surjective a
      obtain ⟨y,rfl⟩ := φ.surjective b
      rw [hmetric,hI,hI,hm1])
  have hla : lam0 D = Real.log (Fintype.card G₀) := by rw [lam0, card_tie]
  refine ClassMaps.of_maps u U Y.T.tau ρ Y.P0.H χ₀ Y.Ps.H χ J I
    (good_of_set Y.T) hm hgood (nbar D) (8 * frg D) (nbar_pos D) hd hnear hU hun
    hj hi hr0 h1 hs0 hs1 ?_ hla hδ
  intro g x hx
  obtain ⟨y,hy,he⟩ := havg g x hx
  refine ⟨φ y,?_,(hI y).trans he⟩
  rw [hlat]
  exact ⟨y,hy,rfl⟩
end Coordinates
#print axioms glued_classes
#print axioms class_maps_of_types
end Cyrilumi.Cotes.Representations
end

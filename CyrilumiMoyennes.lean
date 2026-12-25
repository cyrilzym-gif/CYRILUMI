import PassageRepresentations
import CyrilumiDivisionOrbites

/-!
CYRILUMI · Des moyennes locales non divisées au passage par les orbites
Cyril Szymanski avec ChatGPT et Codex. Interfaces d'Alpöge et Claude, ab0b7522.
La donnée de moyenne est du type de In3.avg_b dans RowGSurj.lean.
On ne suppose pas que l'élément du réseau ambiant est déjà fixé par le
projecteur. La réalisation locale reste à démontrer pour les familles.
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

section Gluing
variable {K : Type} [Field K] [NumberField K] [StarRing K]
    {G : Type} [Group G] [Fintype G] {Bs : DefBase K} {Dt Dg : DefSide Bs}

set_option maxHeartbeats 8000000 in
/-- La moitié du recollement utile à l'arrivée. Une moyenne locale en chaque
place donne un antécédent global unique par injectivité. Les dénominateurs
peuvent dépendre de la place. -/
theorem all_averages (R : IndefData Dt) (Z : IndefData Dg)
    (ρ : Representation K G (Fin Z.D → K)) (H : Subgroup G) (ψ : H →* Kˣ)
    (I : (Fin R.D → K) →ₗ[K] (Fin Z.D → K)) (hi : Function.Injective I)
    (hr : LinearMap.range I = LinearMap.range (epOp ρ ⟨H, ψ⟩))
    (Jt : ∀ w : Place K, Matrix (Fin (Dg.dQ (Z.μ w))) (Fin (Dt.dQ (R.μ w))) K)
    (hjt : ∀ w y, I (R.ι (R.μ w) *ᵥ y) = Z.ι (Z.μ w) *ᵥ (Jt w *ᵥ y))
    (havg : ∀ w, ∀ x ∈ Dg.abelian₂ (Z.μ w), ∃ y ∈ Dt.abelian₂ (R.μ w),
      (Nat.card H : K) • epOp ρ ⟨H, ψ⟩ (Z.ι (Z.μ w) *ᵥ x) =
        Z.ι (Z.μ w) *ᵥ (Jt w *ᵥ y)) :
    ∀ z ∈ Z.RR, ∃ y ∈ R.RR, I y = (Nat.card H : K) • epOp ρ ⟨H, ψ⟩ z := by
  intro z hz
  obtain ⟨u, hu⟩ := (show epOp ρ ⟨H, ψ⟩ z ∈ LinearMap.range I by rw [hr]; exact ⟨z, rfl⟩)
  let A (w : Place K) := matLat (Z.ι (Z.μ w)) (Dg.abelian₂ (Z.μ w))
  let B (w : Place K) := matLat (R.ι (R.μ w)) (Dt.abelian₂ (R.μ w))
  refine ⟨(Nat.card H : K) • u, (glue_iff B _).mpr ?_, ?_⟩
  · intro w
    obtain ⟨c, hc, hcz⟩ := (glue_iff A z).mp hz w
    obtain ⟨y, hy, hv⟩ := avg_image (Z.ι (Z.μ w)) (Dg.abelian₂ (Z.μ w))
      (R.ι (R.μ w)) (Dt.abelian₂ (R.μ w)) I (epOp ρ ⟨H, ψ⟩)
      (Jt w) (Nat.card H : K) (hjt w) (havg w) _ hcz
    have hcy : c • ((Nat.card H : K) • u) = y := by
      apply hi
      rw [map_smul, map_smul, hu, hv, map_smul, smul_comm c (Nat.card H : K)]
    exact ⟨c, hc, hcy.symm ▸ hy⟩
  · rw [map_smul, hu]

end Gluing

section Identification
variable {K W Z : Type} [Field K] [NumberField K] [StarRing K]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    {κ ξ : Type} [Fintype κ] [DecidableEq κ] [Fintype ξ] [DecidableEq ξ] {d : ℕ}

theorem identify_average
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)
    (B : Submodule (𝓞 K) W) (L : Submodule (𝓞 K) (Fin d → K))
    (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (M : Submodule (𝓞 K) Z)
    (φ : (Fin d → K) ≃ₗ[K] W) (J : (Fin d → K) →ₗ[K] Z) (P : Z →ₗ[K] Z)
    (h : ℕ) (hh : 0 < h) (hU : ∀ v, IsUnit (U v).det)
    (hlat : B = L.map (φ.toLinearMap.restrictScalars (𝓞 K)))
    (hmetric : ∀ v x y, majAt c Y v (φ x) (φ y) =
      majAt (Pi.basisFun K (Fin d)) X v x y)
    (hj : Function.Injective J) (hrange : LinearMap.range J = LinearMap.range P)
    (he : ∀ v x y, majAt (Pi.basisFun K (Fin d)) X v x y =
      majAt u (kFrame (fun _ => (h : ℝ)) U) v (J x) (J y))
    (hsand : ∀ z ∈ M, ∃ x ∈ L, J x = (h : K) • P z) :
    ∃ I : W →ₗ[K] Z, Function.Injective I ∧ LinearMap.range I = LinearMap.range P ∧
      (∀ v y, normAt u U v (I y) ^ 2 = (h : ℝ) * normAt c Y v y ^ 2) ∧
      ∀ z ∈ M, ∃ y ∈ B, I y = (h : K) • P z := by
  let I := J ∘ₗ φ.symm.toLinearMap
  have hI (x : Fin d → K) : I (φ x) = J x := by
    change J (φ.symm (φ x)) = J x
    rw [φ.symm_apply_apply]
  refine ⟨I, hj.comp φ.symm.injective, ?_, ?_, ?_⟩
  · rw [← hrange]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨φ.symm y, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨φ x, hI x⟩
  · apply from_embedding c Y u U hU I h hh
    intro v a b
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    rw [hmetric, hI, hI, he]
  · intro z hz
    obtain ⟨x, hx, hJ⟩ := hsand z hz
    refine ⟨φ x, ?_, ?_⟩
    · rw [hlat]
      exact ⟨x, hx, rfl⟩
    · rw [hI, hJ]

end Identification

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
theorem orbit_maps_of_levels (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (q Q : ℝ) (hq : 1 ≤ q) (hroom : q ≤ Q)
    (hg : 24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ))
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ) (M : Submodule (𝓞 K₀) Z)
    (ρ : Representation K₀ G₀ Z) (hgood : eGood Y.T.tau ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (J : (Fin P.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨Y.P0.H, Y.P0.chi⟩))
    (hsub : ∀ x ∈ P.RR, J x ∈ M)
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
    (havg : ∀ z ∈ M, ∃ x ∈ R.RR, J₁ x =
      (Nat.card Y.Ps.H : K₀) • epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩ z) :
    OrbitMaps D P (q) (lam0 D) := by
  have hQ : 1 ≤ Q := hq.trans hroom
  obtain ⟨lev, hd, hδ⟩ := scale_and_levels D hQ hg
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
  obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
  obtain ⟨hm, hnear⟩ := multiplicities Y labs fac lev χ₀ χ hχ₀ hχ
  rw [Integral.epOp_eq_epP ρ Y.P0.H Y.P0.chi χ₀ hχ₀] at hr0
  rw [Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at hr1 havg
  have hs0 := from_embedding (Pi.basisFun K₀ (Fin P.D)) P.XE u U hU J
    (Nat.card Y.P0.H) Nat.card_pos hm0
  obtain ⟨I, hi, h1, hs1, hidx1⟩ := identify_average D.div.RR.b D.div.RR.X u U
    D.div.RR.L R.RR R.XE M φ J₁ (epP Y.Ps.H χ ρ) (Nat.card Y.Ps.H) Nat.card_pos
    hU hlat hmetric hj1 hr1 hm1 havg
  have hla : lam0 D = Real.log (Fintype.card G₀) := by rw [lam0, card_tie]
  have hbudget : 3 * (8 * frg D) * q ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hroom (mul_nonneg (by norm_num) hd)) hδ
  exact OrbitMaps.of_maps u U Y.T.tau ρ Y.P0.H χ₀ Y.Ps.H χ J I
    (good_of_set Y.T) hm hgood (nbar D) (8 * frg D) (nbar_pos D) hd hnear hU hun
    hj hi hr0 h1 hs0 hs1 (fun g x hx => hidx1 _ (hst g _ (hsub x hx))) hla hbudget
end Coordinates
#print axioms all_averages
#print axioms identify_average
#print axioms orbit_maps_of_levels
end Cyrilumi.Cotes.Representations
end

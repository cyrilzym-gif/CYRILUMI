import CyrilumiAller
import CyrilumiRangBlocs
import CyrilumiPlafondLignes

/-!
CYRILUMI · Passage sous multiplicités presque constantes
Cyril Szymanski avec ChatGPT et Codex. À partir des données de représentation
de la formalisation Alpöge et Claude, ab0b7522. Les données de réseau,
la grille de base et les estimations de taille restent des hypothèses.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.Blocs

variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [Group G] [Fintype G]

open Cyrilumi.Paliers
variable [StarRing K] [IsTotallyComplex K]
    {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)


variable {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

set_option maxHeartbeats 8000000 in
theorem almost_constant
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W) (M : Submodule (𝓞 K) Z)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (hsp : Submodule.span K (A : Set V) = ⊤)
    (htp : Submodule.span K (B : Set W) = ⊤)
    (hr : 0 < rDim (realize b X) A) (hs : 0 < rDim (realize c Y) B)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (r₁ : ℕ) (hr1 : 0 < r₁)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (n δ : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ δ) (hd3 : δ ≤ 1/3)
    (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt c Y v y ^ 2)
    (hsub0 : ∀ x ∈ A, J x ∈ M)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) → ∃ y ∈ B, I y = (r₁:K) • z)
    (t Q : ℝ)
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) ≤ Q)
    : muDef c.dualBasis (dualFrame Y) (dualLat B) +
        avgExcess (realize c Y) B (slopeNormalisingConstant K)
          (t-indexHeight (Nat.card H) (Nat.card H₀) r₁) ≤
      muDef b.dualBasis (dualFrame X) (dualLat A) + indexHeight (Nat.card H) (Nat.card H₀) r₁
        + 3*δ*Q + (1+3*δ)*avgExcess (realize b X) A (slopeNormalisingConstant K) t := by
  let N := ⌊(1+δ)*n⌋₊
  have hn' (s : S) : nS (τ s) H χ ≤ N := Nat.le_floor (hnear s).2
  have hlow (s : S) : (N:ℝ) ≤ (1+3*δ) * (nS (τ s) H χ : ℝ) := by
    refine le_trans (Nat.floor_le (by positivity : 0 ≤ (1+δ)*n)) ?_
    have hh : 1+δ ≤ (1+3*δ)*(1-δ) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right hh hn,
      mul_le_mul_of_nonneg_left (hnear s).1 (show 0 ≤ 1+3*δ by positivity)]
  letI : FiniteDimensional K Z := Module.Finite.of_basis u
  letI : FiniteDimensional K V := Module.Finite.of_basis b
  letI : FiniteDimensional K W := Module.Finite.of_basis c
  have hP : IdemP := idemP_of charFacts
  have hC : Core := core_of charFacts keyZero schur hP
  have htot := rank_bound idemE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
    J I hj hi h0 h1 N (3*δ) hlow
  have hnr : (N:ℝ) * rDim (realize b X) A ≤ (1+3*δ) * rDim (realize c Y) B := by
    unfold rDim
    rw [(place_lattice_structure _ _ _ b X hX A hA).2.1,
        (place_lattice_structure _ _ _ c Y hY B hB).2.1]
    unfold rkK
    rw [hsp,htp,finrank_top,finrank_top,Nat.cast_mul,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg (finrank ℚ K) : (0:ℝ) ≤ _)]
  exact index_credit b X c Y u U A B M hX hY hA hB hsp htp hr hs τ ρ H₀ χ₀ H χ
    J I N r₁ hr1 hτ hm hgood hn' hU hun hi h0 h1 hs0 hs1 hsub0 hst hidx1
    (3*δ) t Q (by positivity) hnr hq

#print axioms almost_constant
end Cyrilumi.Blocs
end

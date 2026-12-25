import CyrilumiOrbites
import CyrilumiMarge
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
theorem orbit_constant
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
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
    (havg : ∀ g x, x ∈ A → ∃ y ∈ B,
      I y = ((r₁ * Nat.card H : ℕ):K) • epP H χ ρ (ρ g (J x)))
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
  exact orbit_credit b X c Y u U A B hX hY hA hB hsp htp hr hs τ ρ H₀ χ₀ H χ
    J I N r₁ hr1 hτ hm hgood hn' hU hun hi h0 h1 hs0 hs1 havg
    (3*δ) t Q (by positivity) hnr hq

#print axioms orbit_constant
end Cyrilumi.Blocs
end

open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.Blocs

theorem log_orbit {G : Type} [Group G] [Fintype G] (H H₀ : Subgroup G) :
    0 ≤ indexHeight (Nat.card H) (Nat.card H₀) 1 ∧
    indexHeight (Nat.card H) (Nat.card H₀) 1 ≤
      2 * Real.log (Fintype.card G) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype H₀ := Fintype.ofFinite H₀
  let h := (Nat.card H : ℝ)
  let k := (Nat.card H₀ : ℝ)
  let g := (Fintype.card G : ℝ)
  have a : 1 ≤ h := Nat.one_le_cast.mpr Nat.card_pos
  have b : 1 ≤ k := Nat.one_le_cast.mpr Nat.card_pos
  have ha : h ≤ g := by
    unfold h g
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ H.subtype_injective)
  have hb : k ≤ g := by
    unfold k g
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ H₀.subtype_injective)
  have hc : 1 ≤ h * k := one_le_mul_of_one_le_of_one_le a b
  have hh : h * k ≤ g^2 := by
    have hg : 0 ≤ g := by linarith
    have hk : 0 ≤ k := by linarith
    rw [sq]
    gcongr
  simp only [indexHeight, Nat.cast_one, one_pow, mul_one]
  refine ⟨Real.log_nonneg hc, ?_⟩
  have hx := Real.log_le_log (zero_lt_one.trans_le hc) hh
  rw [Real.log_pow] at hx
  push_cast at hx
  exact hx



section Representation
variable (D : D7) {V Z G : Type}
    [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V]
    [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Group G] [Fintype G]
    {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module D.what₂.LL (T s)] [∀ s, FiniteDimensional D.what₂.LL (T s)]

set_option maxHeartbeats 8000000 in
theorem passage_orbit
    (A : Submodule (𝓞 D.what₂.LL) V)
    (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (hsp : Submodule.span D.what₂.LL (A : Set V) = ⊤)
    (hRR : D.RRFull)
    (hr : 0 < rDim (realize b X) A)
    (hs : 0 < rDim (realize D.div.RR.b D.div.RR.X) D.div.RR.L)
    (τ : ∀ s, Representation D.what₂.LL G (T s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 D.what₂.LL)ˣ) (H : Subgroup G) (χ : H →* (𝓞 D.what₂.LL)ˣ)
    (J : V →ₗ[D.what₂.LL] Z) (I : D.div.RR.V →ₗ[D.what₂.LL] Z) 
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (n δ : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ δ) (hd3 : δ ≤ 1/3)
    (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt D.div.RR.b D.div.RR.X v y ^ 2)
    (havg : ∀ g x, x ∈ A → ∃ y ∈ D.div.RR.L,
      I y = (Nat.card H:D.what₂.LL) • epP H χ ρ (ρ g (J x)))
    (t Q : ℝ)
    (Λ : ℝ) (hla : Λ = Real.log (Fintype.card G))
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) + 28*Λ ≤ Q)
    (hdq : 3*δ*Q ≤ 1)
    (he : avgExcess (realize b X) A (slopeNormalisingConstant D.what₂.LL) t ≤ 26*Λ) :
    PassageAt D t (indexHeight (Nat.card H) (Nat.card H₀) 1)
      (muDef b.dualBasis (dualFrame X) (dualLat A) + 1 + 28*Λ) := by
  have hp := orbit_constant b X D.div.RR.b D.div.RR.X u U A D.div.RR.L
    hX D.div_good.1 hA hRR.1 hsp hRR.2 hr hs τ ρ H₀ χ₀ H χ J I 1 Nat.one_pos
    hτ hm hgood n δ hn hd hd3 hnear hU hun hj hi h0 h1 hs0 hs1 (by simpa only [one_mul] using havg) t (Q-28*Λ)
    (by linarith only [hq])
  have hg := log_orbit H H₀
  rw [← hla] at hg
  have hΛ : 0 ≤ Λ := by linarith only [hg.1,hg.2]
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+3*δ by positivity)
  unfold PassageAt
  refine le_trans hp ?_
  linarith only [hh, hg.2, hdq, mul_nonneg hd hΛ]
end Representation

#print axioms log_orbit
#print axioms passage_orbit
end Cyrilumi.Blocs
end

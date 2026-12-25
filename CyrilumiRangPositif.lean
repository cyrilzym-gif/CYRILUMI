import CyrilumiNormalisations

/-!
CYRILUMI · Positivité du rang d'arrivée
Cyril Szymanski avec ChatGPT et Codex. L'argument de représentation
est celui des modules publics fondés sur Alpöge et Claude, ab0b7522.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.Blocs

section Representation
variable (D : D7) {V Z G : Type}
    [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V]
    [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Group G] [Fintype G]
    {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (u : Basis ξ D.what₂.LL Z)
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module D.what₂.LL (T s)] [∀ s, FiniteDimensional D.what₂.LL (T s)]

include u in
set_option maxHeartbeats 8000000 in
theorem positive_target
    (A : Submodule (𝓞 D.what₂.LL) V)
    (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (hsp : Submodule.span D.what₂.LL (A : Set V) = ⊤)
    (hRR : D.RRFull)
    (hr : 0 < rDim (realize b X) A)
    (τ : ∀ s, Representation D.what₂.LL G (T s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 D.what₂.LL)ˣ) (H : Subgroup G) (χ : H →* (𝓞 D.what₂.LL)ˣ)
    (J : V →ₗ[D.what₂.LL] Z) (I : D.div.RR.V →ₗ[D.what₂.LL] Z) 
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (n δ : ℝ) (hn : 0 < n) (hd3 : δ ≤ 1/3)
    (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    : 0 < rDim (realize D.div.RR.b D.div.RR.X) D.div.RR.L := by
  letI : FiniteDimensional D.what₂.LL Z := Module.Finite.of_basis u
  letI : FiniteDimensional D.what₂.LL V := Module.Finite.of_basis b
  letI : FiniteDimensional D.what₂.LL D.div.RR.V := Module.Finite.of_basis D.div.RR.b
  have hP : IdemP := idemP_of charFacts
  have hC : Core := core_of charFacts keyZero schur hP
  have hlow (s : S) : ((1:ℕ):ℝ) ≤ (1+(0:ℝ)) * (nS (τ s) H χ : ℝ) := by
    have hc : 0 < (1-δ)*n := mul_pos (by linarith only [hd3]) hn
    have hs : 0 < nS (τ s) H χ := by exact_mod_cast hc.trans_le (hnear s).1
    simpa using (Nat.one_le_cast.mpr hs : (1:ℝ) ≤ (nS (τ s) H χ : ℝ))
  have htot := rank_bound idemE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
    J I hj hi h0 h1 1 0 hlow
  simp only [Nat.cast_one,add_zero,one_mul] at htot
  apply lt_of_lt_of_le hr
  unfold rDim
  rw [(place_lattice_structure _ _ _ b X hX A hA).2.1,
      (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 D.div.RR.L hRR.1).2.1]
  unfold rkK
  rw [hsp,hRR.2,finrank_top,finrank_top,Nat.cast_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
end Representation

#print axioms positive_target
end Cyrilumi.Blocs
end

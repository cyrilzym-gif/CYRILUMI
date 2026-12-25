import CyrilumiNormalisations

/-!
CYRILUMI · Budget conjoint de la base et des multiplicités
Cyril Szymanski avec ChatGPT et Codex. L'argument reprend la réserve
de Qb dans ConstantGeTwentyEight (Alpöge et Claude, ab0b7522).
La borne de base et les données de représentation restent explicites.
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
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module D.what₂.LL (T s)] [∀ s, FiniteDimensional D.what₂.LL (T s)]

set_option maxHeartbeats 8000000 in
theorem passage_joint
    (A : Submodule (𝓞 D.what₂.LL) V) (M : Submodule (𝓞 D.what₂.LL) Z)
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
    (hsub0 : ∀ x ∈ A, J x ∈ M)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) → ∃ y ∈ D.div.RR.L, I y = ((Nat.card H):D.what₂.LL) • z)
    (t Q : ℝ)
    (Λ : ℝ) (hla : Λ = Real.log (Fintype.card G))
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) + 28*Λ ≤ Q)
    (hdq : 3*δ*Q ≤ 1)
    (he : avgExcess (realize b X) A (slopeNormalisingConstant D.what₂.LL) t ≤ 24*Λ) :
    PassageAt D t (indexHeight (Nat.card H) (Nat.card H₀) (Nat.card H))
      (muDef b.dualBasis (dualFrame X) (dualLat A) + 1 + 28*Λ) := by
  have hp := almost_constant b X D.div.RR.b D.div.RR.X u U A D.div.RR.L M
    hX D.div_good.1 hA hRR.1 hsp hRR.2 hr hs τ ρ H₀ χ₀ H χ J I (Nat.card H) Nat.card_pos
    hτ hm hgood n δ hn hd hd3 hnear hU hun hj hi h0 h1 hs0 hs1 hsub0 hst hidx1 t (Q-28*Λ)
    (by linarith only [hq])
  have hg := log_group H H₀
  rw [← hla] at hg
  have hΛ : 0 ≤ Λ := by linarith only [hg.1,hg.2]
  have hsum := combine_losses hd hΛ hg.2 hdq he
  unfold PassageAt
  refine le_trans hp ?_
  linarith only [hsum]
end Representation

#print axioms passage_joint
end Cyrilumi.Blocs
end

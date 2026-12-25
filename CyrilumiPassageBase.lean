import CyrilumiBaseEffective
import CyrilumiDeuxBornes
import CyrilumiRangPositif

/-!
CYRILUMI · Passage appliqué au réseau IndefSide de la formalisation
Alpöge et Claude, ab0b7522. Cyril Szymanski avec ChatGPT et Codex.
Le réseau source est exactement le réseau recollé du côté de base.
Les entrées de représentation et les inégalités locales restent requises.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
open Cyrilumi.Blocs Formalism.L2.Indef Formalism.DivisionValues
noncomputable section
namespace Cyrilumi.AmontBase

variable (D : D7) {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    (P : IndefSide Df N)
local notation "b₀" => Pi.basisFun D.what₂.LL (Fin P.D)

variable {Z G : Type}
    [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Group G] [Fintype G]
    {ξ : Type} [Fintype ξ] [DecidableEq ξ]
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module D.what₂.LL (T s)] [∀ s, FiniteDimensional D.what₂.LL (T s)]

set_option maxHeartbeats 8000000 in
theorem side_passage (hG : LatticeGlue) (wf : Df.WF)
    (M : Submodule (𝓞 D.what₂.LL) Z) (hRR : D.RRFull)
    (τ : ∀ s, Representation D.what₂.LL G (T s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 D.what₂.LL)ˣ) (H : Subgroup G) (χ : H →* (𝓞 D.what₂.LL)ˣ)
    (J : (Fin P.D → D.what₂.LL) →ₗ[D.what₂.LL] Z) (I : D.div.RR.V →ₗ[D.what₂.LL] Z) 
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (n δ : ℝ) (hn : 0 < n) (hd : 0 ≤ δ)
    (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b₀ P.XE v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt D.div.RR.b D.div.RR.X v y ^ 2)
    (hsub0 : ∀ x ∈ P.RR, J x ∈ M)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) → ∃ y ∈ D.div.RR.L, I y = ((Nat.card H):D.what₂.LL) • z)
    (T₀ Q Λ : ℝ) (hla : Λ = Real.log (Fintype.card G))
    (hQ : 1 ≤ Q) (hdq : 3*δ*Q ≤ 1) (limits : D.what₂.Word → ℝ)
    (hb : ∀ j, (T₀-kMean P.κ) + P.muCC + 28*Λ ≤ Q ∧
        P.muCC + 1 + 28*Λ ≤ limits j)
    (he : avgExcess (realize b₀ P.XE) P.RR
        (slopeNormalisingConstant D.what₂.LL) (T₀-kMean P.κ) ≤ 24*Λ) :
    ∃ H p : ℝ, 0 ≤ H ∧ PassageAt D (T₀-kMean P.κ) H p ∧ ∀ j, p ≤ limits j := by
  obtain ⟨hA,hsp,hr⟩ := side_full P hG wf
  obtain ⟨j⟩ := (inferInstance : Nonempty D.what₂.Word)
  have hd3 : δ ≤ 1/3 := by
    have d := mul_le_mul_of_nonneg_left hQ hd
    linarith only [d,hdq]
  have hs := positive_target D b₀ P.XE u P.RR P.frames.1 hA hsp hRR hr
    τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn hd3 hnear hj hi h0 h1
  have ha := passage_joint D b₀ P.XE u U P.RR M P.frames.1 hA hsp hRR hr hs
    τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn.le hd hd3 hnear hU hun hj hi h0 h1
    hs0 hs1 hsub0 hst hidx1 (T₀-kMean P.κ) Q Λ hla (hb j).1 hdq he
  exact ⟨_,P.muCC + 1 + 28*Λ,(log_group H H₀).1,ha,fun v => (hb v).2⟩

#print axioms side_passage
end Cyrilumi.AmontBase
end

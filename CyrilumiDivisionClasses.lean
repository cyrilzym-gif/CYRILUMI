import CyrilumiMargeClasses
import CyrilumiDivisionDirecte
open Cyrilumi.Cosets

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
theorem side_class (hG : LatticeGlue) (wf : Df.WF)
    (hRR : D.RRFull)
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
    (havg : ∀ g x, x ∈ P.RR → ∃ y ∈ D.div.RR.L,
      I y = (width H H₀ g:D.what₂.LL) • epP H χ ρ (ρ g (J x)))
    (T₀ Q Λ : ℝ) (hla : Λ = Real.log (Fintype.card G))
    (hQ : 1 ≤ Q) (hdq : 3*δ*Q ≤ 1) (limits : D.what₂.Word → ℝ)
    (hb : ∀ j, (T₀-kMean P.κ) + P.muCC + 28*Λ ≤ Q ∧
        P.muCC + 1 + 28*Λ ≤ limits j)
    (he : avgExcess (realize b₀ P.XE) P.RR
        (slopeNormalisingConstant D.what₂.LL) (T₀-kMean P.κ) ≤ 27*Λ) :
    ∃ H p : ℝ, 0 ≤ H ∧ PassageAt D (T₀-kMean P.κ) H p ∧ ∀ j, p ≤ limits j := by
  obtain ⟨hA,hsp,hr⟩ := side_full P hG wf
  obtain ⟨j⟩ := (inferInstance : Nonempty D.what₂.Word)
  have hd3 : δ ≤ 1/3 := by
    have d := mul_le_mul_of_nonneg_left hQ hd
    linarith only [d,hdq]
  have hs := positive_target D b₀ P.XE u P.RR P.frames.1 hA hsp hRR hr
    τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn hd3 hnear hj hi h0 h1
  have ha := passage_class D b₀ P.XE u U P.RR P.frames.1 hA hsp hRR hr hs
    τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn.le hd hd3 hnear hU hun hj hi h0 h1
    hs0 hs1 havg (T₀-kMean P.κ) Q Λ hla (hb j).1 hdq he
  exact ⟨_,P.muCC + 1 + 28*Λ,(show 0 ≤ Λ by rw [hla]; exact Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)),ha,fun v => (hb v).2⟩

#print axioms side_class
end Cyrilumi.AmontBase
end

open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

noncomputable section
namespace Cyrilumi.Cotes

section Point
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    {P : IndefSide Df N}

/-- Les espaces et groupes peuvent varier avec le point de la famille.
Les deux injections se rapportent aux réseaux fixés par P et D. -/
inductive ClassMaps (D₀ : D7) {B₀ : DefBase D₀.what₂.LL}
    {D₁ : DefSide B₀} {N₀ : IndefNum B₀} (R : IndefSide D₁ N₀) (Q Λ : ℝ) : Prop where
  | of_maps {Z G : Type}
      [AddCommGroup Z] [Module D₀.what₂.LL Z] [Module (𝓞 D₀.what₂.LL) Z]
      [IsScalarTower (𝓞 D₀.what₂.LL) D₀.what₂.LL Z] [Group G] [Fintype G]
      {ξ : Type} [Fintype ξ] [DecidableEq ξ]
      (u : Basis ξ D₀.what₂.LL Z) (U : InfinitePlace D₀.what₂.LL → Matrix ξ ξ ℂ)
      {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
      [∀ s, Module D₀.what₂.LL (T s)] [∀ s, FiniteDimensional D₀.what₂.LL (T s)]
      (τ : ∀ s, Representation D₀.what₂.LL G (T s)) (ρ : Representation D₀.what₂.LL G Z)
      (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 D₀.what₂.LL)ˣ)
      (H : Subgroup G) (χ : H →* (𝓞 D₀.what₂.LL)ˣ)
      (J : (Fin R.D → D₀.what₂.LL) →ₗ[D₀.what₂.LL] Z) (I : D₀.div.RR.V →ₗ[D₀.what₂.LL] Z)
      (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
      (n δ : ℝ) (hn : 0 < n) (hd : 0 ≤ δ)
      (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
      (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
      (hj : Function.Injective J) (hi : Function.Injective I)
      (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
      (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
      (hs0 : ∀ v x, normAt u U v (J x) ^ 2 =
        (Nat.card H₀:ℝ) * normAt (Pi.basisFun D₀.what₂.LL (Fin R.D)) R.XE v x ^ 2)
      (hs1 : ∀ v y, normAt u U v (I y) ^ 2 =
        (Nat.card H:ℝ) * normAt D₀.div.RR.b D₀.div.RR.X v y ^ 2)
      (havg : ∀ g x, x ∈ R.RR → ∃ y ∈ D₀.div.RR.L,
        I y = (width H H₀ g:D₀.what₂.LL) • epP H χ ρ (ρ g (J x)))
      (hla : Λ = Real.log (Fintype.card G)) (hdq : 3*δ*Q ≤ 1) :
      ClassMaps D₀ R Q Λ

set_option maxHeartbeats 12000000 in
theorem passage_class_cap
    (wf : Df.WF) (hRR : D.RRFull) (B : ℝ) (hμ : P.muCC ≤ B) (T₀ Λ : ℝ)
    (maps : ClassMaps D P (max 1 ((T₀ - kMean P.κ) + B + 28*Λ)) Λ)
    (he : avgExcess (realize (Pi.basisFun D.what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant D.what₂.LL) (T₀ - kMean P.κ) ≤ 27*Λ)
    (limits : D.what₂.Word → ℝ)
    (words : ∀ j, B + 1 + 28*Λ ≤ limits j) :
    ∃ H p : ℝ, 0 ≤ H ∧ PassageAt D (T₀ - kMean P.κ) H p ∧ ∀ j, p ≤ limits j := by
  have hb (j : D.what₂.Word) :
      (T₀ - kMean P.κ) + P.muCC + 28*Λ ≤ max 1 ((T₀ - kMean P.κ) + B + 28*Λ) ∧
        P.muCC + 1 + 28*Λ ≤ limits j := by
    refine ⟨le_trans ?_ (le_max_right _ _), le_trans ?_ (words j)⟩
    · exact add_le_add (add_le_add le_rfl hμ) le_rfl
    · exact add_le_add (add_le_add hμ le_rfl) le_rfl
  cases maps with
  | @of_maps Z G zadd zm zom ztower gg fg ξ fξ dξ u U S fS T ta tm tfd τ ρ
      H₀ χ₀ H χ J I hτ hm hgood n δ hn hd hnear hU hun hj hi
      h0 h1 hs0 hs1 havg hla hdq =>
    letI : AddCommGroup Z := zadd
    letI : Module D.what₂.LL Z := zm
    letI : Module (𝓞 D.what₂.LL) Z := zom
    letI : IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z := ztower
    letI : Group G := gg
    letI : Fintype G := fg
    letI : Fintype ξ := fξ
    letI : DecidableEq ξ := dξ
    letI : Fintype S := fS
    letI : ∀ s, AddCommGroup (T s) := ta
    letI : ∀ s, Module D.what₂.LL (T s) := tm
    letI : ∀ s, FiniteDimensional D.what₂.LL (T s) := tfd
    exact side_class D P u U lattice_gluing wf hRR τ ρ H₀ χ₀ H χ J I hτ hm hgood
      n δ hn hd hnear hU hun hj hi h0 h1 hs0 hs1 havg T₀ _ Λ hla
      (le_max_left _ _) hdq limits hb he

end Point

variable {eps : ℝ} (Fm : FamP eps)

def ClassPoint (x : ℝ) (i : Fm.Ix x) (A C e : ℝ) : Prop :=
  SixPieces (Fm.L x i) C e ∧
  ∃ (Bs : DefBase (Fm.D x i).what₂.LL) (Df : DefSide Bs) (N : IndefNum Bs)
      (P : IndefSide Df N) (b : BasePlaces P) (Λ : ℝ),
    Df.WF ∧ kappaAt Fm x i = kMean P.κ ∧
    ClassMaps (Fm.D x i) P (max 1 (baseCut Fm x i A + b.direct + 28*Λ)) Λ ∧
    avgExcess (realize (Pi.basisFun (Fm.D x i).what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant (Fm.D x i).what₂.LL) (baseCut Fm x i A) ≤ 27*Λ ∧
    ∀ j, b.direct + 1 + 28*Λ ≤ limitAt (Fm.L x i) C e j

set_option maxHeartbeats 12000000 in
theorem base_division_of_classes
    {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, ClassPoint Fm x i A C e) :
    BaseDivision Fm e CH := by
  refine ⟨A, C, x₀, ha, fun x hx i => ?_⟩
  obtain ⟨six, Bs, Df, N, P, b, Λ, wf, hk, maps, he, words⟩ := sides x hx i
  have ht : baseCut Fm x i A = x ^ A * (Fm.L x i).sc.b - kMean P.κ := by
    unfold baseCut
    rw [hk]
  refine ⟨six, ?_⟩
  rw [ht] at maps he ⊢
  exact passage_class_cap (D := Fm.D x i) (P := P) wf six.2.2.2.1 b.direct (b.dual_direct wf)
    (x ^ A * (Fm.L x i).sc.b) Λ maps he (limitAt (Fm.L x i) C e) words

theorem fixed_of_classes {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, ClassPoint Fm x i A C e) :
    FixedDivision Fm e CH :=
  fixed_of_base Fm (base_division_of_classes Fm ha sides)

#print axioms passage_class_cap
#print axioms base_division_of_classes
#print axioms fixed_of_classes
end Cyrilumi.Cotes
end

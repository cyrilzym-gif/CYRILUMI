import CyrilumiComparaisonLocale

/-!
CYRILUMI · Réduction de la réserve au plafond signé
Cyril Szymanski avec ChatGPT et Codex. L'interface de représentation est
celle de CyrilumiCotes. On conserve les groupes, les applications, les
réseaux, les multiplicités, les mots et les bases locales.
-/
open Module NumberField IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (realize)
open Formalism.L2.Indef
open Cyrilumi.Cotes Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.Cotes
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    {P : IndefSide Df N}

theorem SideMaps.smaller {q Q Λ : ℝ} (h : SideMaps D P Q Λ) (hle : q ≤ Q) :
    SideMaps D P q Λ := by
  cases h with
  | @of_maps Z G zadd zm zom ztower gg fg ξ fξ dξ u U S fS T ta tm tfd M τ ρ
      H₀ χ₀ H χ J I hτ hm hgood n δ hn hd hnear hU hun hj hi
      h0 h1 hs0 hs1 hsub0 hst hidx1 hla hdq =>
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
    exact SideMaps.of_maps u U M τ ρ H₀ χ₀ H χ J I hτ hm hgood n δ hn hd hnear hU hun
      hj hi h0 h1 hs0 hs1 hsub0 hst hidx1 hla
      ((mul_le_mul_of_nonneg_left hle (mul_nonneg (by norm_num) hd)).trans hdq)

variable {eps : ℝ} (Fm : FamP eps)

def DirectPoint (x : ℝ) (i : Fm.Ix x) (A C e : ℝ) : Prop :=
  SixPieces (Fm.L x i) C e ∧
  ∃ (Bs : DefBase (Fm.D x i).what₂.LL) (Df : DefSide Bs) (N : IndefNum Bs)
      (P : IndefSide Df N) (b : BasePlaces P) (Λ : ℝ),
    Df.WF ∧ kappaAt Fm x i = kMean P.κ ∧
    SideMaps (Fm.D x i) P (max 1 (baseCut Fm x i A + b.direct + 28*Λ)) Λ ∧
    avgExcess (realize (Pi.basisFun (Fm.D x i).what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant (Fm.D x i).what₂.LL) (baseCut Fm x i A) ≤ 24*Λ ∧
    ∀ j, b.direct + 1 + 28*Λ ≤ limitAt (Fm.L x i) C e j

set_option maxHeartbeats 12000000 in
theorem base_division_of_direct
    {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, DirectPoint Fm x i A C e) :
    BaseDivision Fm e CH := by
  refine ⟨A, C, x₀, ha, fun x hx i => ?_⟩
  obtain ⟨six, Bs, Df, N, P, b, Λ, wf, hk, maps, he, words⟩ := sides x hx i
  have ht : baseCut Fm x i A = x ^ A * (Fm.L x i).sc.b - kMean P.κ := by
    unfold baseCut
    rw [hk]
  refine ⟨six, ?_⟩
  rw [ht] at maps he ⊢
  exact passage_from_cap (D := Fm.D x i) (P := P) wf six.2.2.2.1 b.direct (b.dual_direct wf)
    (x ^ A * (Fm.L x i).sc.b) Λ maps he (limitAt (Fm.L x i) C e) words

theorem fixed_of_direct {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, DirectPoint Fm x i A C e) :
    FixedDivision Fm e CH :=
  fixed_of_base Fm (base_division_of_direct Fm ha sides)

theorem direct_of_side {x A C e : ℝ} (i : Fm.Ix x)
    (h : SidePoint Fm x i A C e) : DirectPoint Fm x i A C e := by
  obtain ⟨six, Bs, Df, N, P, b, Λ, wf, hk, maps, he, words⟩ := h
  refine ⟨six,Bs,Df,N,P,b,Λ,wf,hk,maps.smaller ?_,he,fun j => le_trans ?_ (words j)⟩
  · exact max_le_max le_rfl (add_le_add (add_le_add le_rfl b.direct_le) le_rfl)
  · exact add_le_add (add_le_add b.direct_le le_rfl) le_rfl

#print axioms SideMaps.smaller
#print axioms base_division_of_direct
#print axioms fixed_of_direct
#print axioms direct_of_side
end Cyrilumi.Cotes
end

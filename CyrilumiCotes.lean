import CoteComplet
import Formalism.SharpRestriction.GlobalTheoremInputs

/-!
CYRILUMI · Raccord de la base recollée à la division à seuil fixe
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.

Les notations de réseau, les estimations de IndefSide.boundsMu et les
théorèmes géométriques proviennent de la formalisation Alpöge et Claude,
leanprover-community/riemann-hypothesis, révision ab0b7522. Les données de
représentation sont celles de Cyrilumi.AmontBase.side_passage.

On évalue les termes locaux sur un seul support et sur les mêmes bases
pour tous les mots. Les deux erreurs locales sont prises à leur valeur
exacte, sans postuler de majorants terme à terme. Le même plafond numérique
sert à la réserve de transport et à toutes les comparaisons de division.

Restent à fournir les six autres clauses, les données de base et
de représentation, le contrôle d'excès au seuil indiqué et la comparaison
numérique avec chaque mot. Aucune conclusion inconditionnelle sur RH.
-/

open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

noncomputable section
namespace Cyrilumi.Cotes

variable {eps : ℝ}

def limitAt {D : D7} (L : SizeData₂ D) (C e : ℝ) (i : D.what₂.Word) : ℝ :=
  L.MAIN i + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
    C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps) - D.div.h i + L.Fo

def SixPieces {D : D7} (L : SizeData₂ D) (C _Cabs : ℝ) : Prop :=
  D.div.OneMapIntoCC ∧ L.ZeroAbove ∧ BesselId D ∧ D.RRFull ∧
  (∀ u, D.div.Bk u ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) ≤
    D.div.h u) ∧
  (∀ u, ∀ j ∈ SizeData₂.lifts D, |(∑ w ∈ L.supp, SizeData₂.sz w (L.E u j w)) -
    (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ))| ≤ C * L.B0)

def BaseDivision (Fm : FamP eps) (e CH : ℝ) : Prop :=
  ∃ A C x0 : ℝ, max A (scalePower Fm.Ct) + 1 ≤ CH ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x,
    SixPieces (Fm.L x i) C e ∧ ∃ H p : ℝ, 0 ≤ H ∧
      PassageAt (Fm.D x i) (baseCut Fm x i A) H p ∧
      ∀ j, p ≤ limitAt (Fm.L x i) C e j

def FixedDivision (Fm : FamP eps) (e CH : ℝ) : Prop :=
  ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
    SixPieces (Fm.L x i) C e ∧
    (x ∉ Fm.Win → ∀ u, (Fm.D x i).div.RR.muDual ≤ limitAt (Fm.L x i) C e u) ∧
    (x ∈ Fm.Win → ∀ u, (Fm.D x i).div.RR.muDual +
      Cyrilumi.QuotientHN.quotientCost (Fm.D x i) (cutoff Fm x i CH) 0 ≤ limitAt (Fm.L x i) C e u)

theorem fixed_of_base (Fm : FamP eps) {e CH : ℝ}
    (h : BaseDivision Fm e CH) : FixedDivision Fm e CH := by
  obtain ⟨A,C,x0,he,h⟩ := h
  refine ⟨C,max x0 9,fun x hx i => ?_⟩
  obtain ⟨six,H,p,hh,hp,hlim⟩ := h x (le_of_max_le_left hx) i
  have hr := six.2.2.2.1
  exact ⟨six,fun _ j => (ordinary_of_passage _ hr hp).trans (hlim j),
    fun _ j => (price_of_passage Fm i hr (le_of_max_le_right hx) he hh hp).trans (hlim j)⟩

section Places
variable {K : Type} [Field K] [NumberField K] [StarRing K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs}

/-- Une base locale par couple (type, place) et un support commun. -/
structure BasePlaces (P : IndefSide Df N) where
  untwisted : P.toIndefData.Untwisted N
  eb : ∀ t, HeightOneSpectrum (𝓞 K) → Fin (Df.dQ t) → Fin (Df.dQ t) → K
  basis : ∀ t y, IsLocBasis (Df.abelian₂ t) y (eb t y)
  Sy : Finset (HeightOneSpectrum (𝓞 K))
  cover : P.Tw ⊆ Sy
  outside : ∀ y, y ∉ Sy → vw y (Df.Gm eb (P.μ y) y) = 0

namespace BasePlaces
variable {P : IndefSide Df N} (b : BasePlaces P)

def gramValue (y : HeightOneSpectrum (𝓞 K)) : ℝ :=
  (vw y (Df.Gm b.eb (P.μ y) y) : ℝ) / (P.D : ℝ)

def residual (R : IndefSide Df N) (y : HeightOneSpectrum (𝓞 K)) (j : Bs.J) : ℝ :=
  (jw (Df.HT j (R.μ y)) y (Df.Tl j (R.μ y)) : ℝ) -
    ((ramw y : ℝ) * N.J0 (R.μ y) y j) * (R.D : ℝ)

def gramSum : ℝ := ∑ y ∈ b.Sy, lw y * b.gramValue y

def errorAt (R : IndefSide Df N) (j : Bs.J) : ℝ :=
  ∑ y ∈ R.Tw, lw y * residual R y j / (R.D : ℝ)

def ramSum : ℝ := ∑ y ∈ b.Sy, lw y * (2 / ellw y ^ 2)

/-- Le signe positif de kMean correspond à la pente du dual de la base. -/
def ceiling : ℝ :=
  kMean P.κ + (∑ j, N.l3 j) +
    2 * (∑ j, ∑ y ∈ P.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) +
    b.gramSum + (∑ j, (N.E1 j + errorAt P j)) + b.ramSum

set_option maxHeartbeats 8000000 in
theorem dual_le [IsTotallyComplex K]
    (wf : Df.WF) : P.muCC ≤ b.ceiling := by
  have hd : 0 < (P.D : ℝ) := by exact_mod_cast P.toIndefRows.D_pos
  have hi : ∀ y ∈ b.Sy, (vw y (Df.Gm b.eb (P.μ y) y) : ℝ) ≤
      (P.D : ℝ) * b.gramValue y := by
    intro y _
    unfold gramValue
    apply le_of_eq
    rw [mul_comm (P.D : ℝ), div_mul_cancel₀ _ hd.ne']
  have hiv : ∀ y ∈ P.Tw, ∀ j, (jw (Df.HT j (P.μ y)) y (Df.Tl j (P.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * N.J0 (P.μ y) y j) * (P.D : ℝ) + residual P y j := by
    intro y _ j
    unfold residual
    exact le_of_eq (by ring)
  exact P.boundsMu Formalism.DivisorInequality.slope_bounds spectral_determinant_formula
    gram_determinant_quotient_metric lattice_gluing ramified_basic_bound wf b.untwisted b.eb b.basis
    b.Sy b.cover b.outside b.gramSum b.ramSum (errorAt P) b.gramValue (residual P)
    hi le_rfl hiv (fun _ => le_rfl) le_rfl

end BasePlaces

/-- La plus petite réserve garantie par le plafond commun et par 1. -/
def reserveFor {P : IndefSide Df N} (b : BasePlaces P) (t Λ : ℝ) : ℝ :=
  max 1 (t + b.ceiling + 28*Λ)

/-- Une seule borne pour la somme hauteur et pente suffit à la grille.
Le budget de décalage peut porter sur le rang au-dessus du seuil. -/
theorem grid_of_total [IsTotallyComplex K] (P : IndefSide Df N) (wf : Df.WF)
    {W ι : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] [Fintype ι] [DecidableEq ι]
    (c : Basis ι K W) (Y : InfinitePlace K → Matrix ι ι ℂ)
    (hY : ∀ v, IsUnit (Y v).det)
    (B : Submodule (𝓞 K) W) (hB : B.FG) (f : (Fin P.D → K) →ₗ[K] W)
    (hmap : P.RR.map (f.restrictScalars (𝓞 K)) ≤ B) (hi : Function.Injective f)
    {T₀ η Λ : ℝ} (hη : 0 ≤ η)
    (ht : muMaxDef c Y B + htMap (Pi.basisFun K (Fin P.D)) (kFrame P.κ P.XE) c Y f ≤ T₀ + η)
    (hs : η ≤ 24*Λ ∨ η *
      (dimCut (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
        (slopeNormalisingConstant K) (T₀ - kMean P.κ) /
        rDim (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR) ≤ 24*Λ) :
    avgExcess (realize (Pi.basisFun K (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant K) (T₀ - kMean P.κ) ≤ 24*Λ := by
  exact side_grid P lattice_gluing wf c Y hY B hB f hmap hi
    (muMaxDef c Y B) (htMap (Pi.basisFun K (Fin P.D)) (kFrame P.κ P.XE) c Y f)
    (muMaxDef c Y B) 0 0 0 0 T₀ η Λ le_rfl le_rfl le_rfl (by norm_num)
    (by simp) hη (by simpa using ht) hs
end Places

section Point
variable {D : D7} {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    {P : IndefSide Df N}

set_option maxHeartbeats 8000000 in
/-- Application facultative de la clause de division d'un mot. Le support,
la base, le coût des places et la normalisation ne changent pas avec j. -/
theorem limit_from_places (L : SizeData₂ D) (b : BasePlaces P)
    (σ : Bs.J ≃ Fin D.R.m) (tie : ∀ y k, N.F0 y k = L.F ((σ k).val + 1) (D.plEq.symm y))
    (j : D.what₂.Word) {C e Λ w El3 err c m lam h rhs : ℝ}
    (main : (∑ k, N.l3 k) ≤ w + El3)
    (errors : El3 + b.gramSum + (∑ k, (N.E1 k + BasePlaces.errorAt P k)) + b.ramSum ≤ err)
    (rule : DivisionRule w err (1+c*(m*lam)) h rhs)
    (hc : 28 ≤ c) (hm : 1 ≤ m) (hl : 0 ≤ lam) (hΛ : Λ ≤ lam)
    (hh : h - kMean P.κ = D.div.h j)
    (hr : rhs ≤ L.MAIN j + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
      C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps)) :
    b.ceiling + 1 + 28*Λ ≤ limitAt L C e j := by
  have hf : 2 * (∑ k, ∑ y ∈ P.Tw, lw y * ((ramw y : ℝ) * N.F0 y k)) = L.Fo :=
    Cyrilumi.Places.two_sum_eq_Fo L σ P.Tw N.F0 tie (fun y hy k => (b.untwisted y hy k).2)
  have hbase : b.ceiling - kMean P.κ ≤ w + L.Fo + err := by
    unfold BasePlaces.ceiling
    rw [hf]
    linarith only [main, errors]
  have hlim := limit_of_record rule hbase hc hm hl hΛ hr
  rw [hh] at hlim
  exact hlim

/-- Les espaces et groupes peuvent varier avec le point de la famille.
Les deux injections se rapportent aux réseaux fixés par P et D. -/
inductive SideMaps (D₀ : D7) {B₀ : DefBase D₀.what₂.LL}
    {D₁ : DefSide B₀} {N₀ : IndefNum B₀} (R : IndefSide D₁ N₀) (Q Λ : ℝ) : Prop where
  | of_maps {Z G : Type}
      [AddCommGroup Z] [Module D₀.what₂.LL Z] [Module (𝓞 D₀.what₂.LL) Z]
      [IsScalarTower (𝓞 D₀.what₂.LL) D₀.what₂.LL Z] [Group G] [Fintype G]
      {ξ : Type} [Fintype ξ] [DecidableEq ξ]
      (u : Basis ξ D₀.what₂.LL Z) (U : InfinitePlace D₀.what₂.LL → Matrix ξ ξ ℂ)
      {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
      [∀ s, Module D₀.what₂.LL (T s)] [∀ s, FiniteDimensional D₀.what₂.LL (T s)]
      (M : Submodule (𝓞 D₀.what₂.LL) Z)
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
      (hsub0 : ∀ x ∈ R.RR, J x ∈ M)
      (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
      (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) →
        ∃ y ∈ D₀.div.RR.L, I y = ((Nat.card H):D₀.what₂.LL) • z)
      (hla : Λ = Real.log (Fintype.card G)) (hdq : 3*δ*Q ≤ 1) :
      SideMaps D₀ R Q Λ

set_option maxHeartbeats 12000000 in
theorem passage_from_cap
    (wf : Df.WF) (hRR : D.RRFull) (B : ℝ) (hμ : P.muCC ≤ B) (T₀ Λ : ℝ)
    (maps : SideMaps D P (max 1 ((T₀ - kMean P.κ) + B + 28*Λ)) Λ)
    (he : avgExcess (realize (Pi.basisFun D.what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant D.what₂.LL) (T₀ - kMean P.κ) ≤ 24*Λ)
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
    exact side_passage D P u U lattice_gluing wf M hRR τ ρ H₀ χ₀ H χ J I hτ hm hgood
      n δ hn hd hnear hU hun hj hi h0 h1 hs0 hs1 hsub0 hst hidx1 T₀ _ Λ hla
      (le_max_left _ _) hdq limits hb he

theorem passage_from_places
    (wf : Df.WF) (hRR : D.RRFull) (b : BasePlaces P) (T₀ Λ : ℝ)
    (maps : SideMaps D P (reserveFor b (T₀ - kMean P.κ) Λ) Λ)
    (he : avgExcess (realize (Pi.basisFun D.what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant D.what₂.LL) (T₀ - kMean P.κ) ≤ 24*Λ)
    (limits : D.what₂.Word → ℝ)
    (words : ∀ j, b.ceiling + 1 + 28*Λ ≤ limits j) :
    ∃ H p : ℝ, 0 ≤ H ∧ PassageAt D (T₀ - kMean P.κ) H p ∧ ∀ j, p ≤ limits j := by
  exact passage_from_cap (D := D) (P := P) wf hRR b.ceiling (b.dual_le wf) T₀ Λ maps he limits words
end Point

variable (Fm : FamP eps)

/-- L'identité des moyennes suffit. Le lemme Cyrilumi.Blocs.kappa_eq la
donne en particulier sous l'identification place par place de kapR et κ. -/
def SidePoint (x : ℝ) (i : Fm.Ix x) (A C e : ℝ) : Prop :=
  SixPieces (Fm.L x i) C e ∧
  ∃ (Bs : DefBase (Fm.D x i).what₂.LL) (Df : DefSide Bs) (N : IndefNum Bs)
      (P : IndefSide Df N) (b : BasePlaces P) (Λ : ℝ),
    Df.WF ∧ kappaAt Fm x i = kMean P.κ ∧
    SideMaps (Fm.D x i) P (reserveFor b (baseCut Fm x i A) Λ) Λ ∧
    avgExcess (realize (Pi.basisFun (Fm.D x i).what₂.LL (Fin P.D)) P.XE) P.RR
      (slopeNormalisingConstant (Fm.D x i).what₂.LL) (baseCut Fm x i A) ≤ 24*Λ ∧
    ∀ j, b.ceiling + 1 + 28*Λ ≤ limitAt (Fm.L x i) C e j

set_option maxHeartbeats 12000000 in
theorem base_division_of_sides
    {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, SidePoint Fm x i A C e) :
    BaseDivision Fm e CH := by
  refine ⟨A, C, x₀, ha, fun x hx i => ?_⟩
  obtain ⟨six, Bs, Df, N, P, b, Λ, wf, hk, maps, he, words⟩ := sides x hx i
  have ht : baseCut Fm x i A = x ^ A * (Fm.L x i).sc.b - kMean P.κ := by
    unfold baseCut
    rw [hk]
  refine ⟨six, ?_⟩
  rw [ht] at maps he ⊢
  exact passage_from_places (D := Fm.D x i) wf six.2.2.2.1 b
    (x ^ A * (Fm.L x i).sc.b) Λ maps he (limitAt (Fm.L x i) C e) words

theorem fixed_of_sides {A C e CH x₀ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (sides : ∀ x ≥ x₀, ∀ i : Fm.Ix x, SidePoint Fm x i A C e) :
    FixedDivision Fm e CH :=
  fixed_of_base Fm (base_division_of_sides Fm ha sides)

#print axioms fixed_of_base
#print axioms fixed_of_sides
#print axioms BasePlaces.dual_le
#print axioms grid_of_total
#print axioms limit_from_places
#print axioms passage_from_cap
#print axioms passage_from_places
#print axioms base_division_of_sides
end Cyrilumi.Cotes
end

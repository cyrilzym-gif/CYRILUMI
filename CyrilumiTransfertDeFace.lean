import CyrilumiDonneesDeFace
import CyrilumiCibleColonnes

/-!
CYRILUMI · Les colonnes de la face sont la vraie cible
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les données géométriques résiduelles sont celles du groupe du paquet.
La cible, ses coordonnées et son identification métrique sont lues dans F.
-/
open NumberField Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.HermitianLatticesTheory (majAt)
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations Cyrilumi.Cosets
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.TypesLocaux Cyrilumi.BlocsEntiers

open Formalism.L2.DIV Cyrilumi.Portee Cyrilumi.Paliers
open Formalism.MainNotions.PrimeDegreeVariant (frg)
open scoped Matrix

noncomputable section
namespace Cyrilumi.Transfert

namespace Face
variable {D : D7} {L : SizeData₂ D} {Rw : DivisionRowsFace L} {C e : ℝ}

inductive Geometry (F : DivisionPackageFace Rw C e) : Prop where
  | realizeFace
  {Z ξ G : Type} [Group G] [Fintype G]
  [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
  [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]
  {E : Type} [Fintype E] {W : E → Type} [∀ s, AddCommGroup (W s)]
  [∀ s, Module D.what₂.LL (W s)] [∀ s, FiniteDimensional D.what₂.LL (W s)]
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    (τ : ∀ s, Representation D.what₂.LL G (W s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (ψ₀ : H₀ →* D.what₂.LLˣ) (H : Subgroup G) (ψ : H →* D.what₂.LLˣ)
    (n : ℝ) (hn : 0 < n)
    (card : lam0 D = Real.log (Fintype.card G))
    (ht : IsGood τ) (hm : ∀ s, nOf (τ s) ⟨H₀,ψ₀⟩ = 1)
    (hnear : ∀ s, (1-(source F).n.de)*n ≤ (nOf (τ s) ⟨H,ψ⟩ : ℝ) ∧
                  (nOf (τ s) ⟨H,ψ⟩ : ℝ) ≤ (1+(source F).n.de)*n)
    (hgood : eGood τ ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin F.Pk.core.base.D → D.what₂.LL) →ₗ[D.what₂.LL] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨H₀,ψ₀⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun D.what₂.LL (Fin F.Pk.core.base.D)) F.Pk.core.base.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H₀ : ℝ)) U) v (J x) (J y))
    (J₁ : (Fin F.Pk.core.cols.D → D.what₂.LL) →ₗ[D.what₂.LL] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨H,ψ⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun D.what₂.LL (Fin F.Pk.core.cols.D)) F.Pk.core.cols.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H : ℝ)) U) v (J₁ x) (J₁ y))
    (blocks : ∀ t, (t,t) ∈ pairs F.Pk.core.base.toIndefData (F.Pk.core.cols.toIndefData) →
      Linked ρ H₀ ψ₀ H ψ J J₁ (localLat F.Pk.core.base.toIndefData t) (localLat (F.Pk.core.cols.toIndefData) t)) :
    Geometry F

set_option maxHeartbeats 18000000 in
theorem Geometry.maps {F : DivisionPackageFace Rw C e} (geo : Geometry F) (q : ℝ)
    (hd : 0 ≤ (source F).n.de) (hs : 3 * (source F).n.de * q ≤ 1) :
    ClassMaps D (source F).p q (lam0 D) := by
  cases geo with
  | realizeFace u U τ ρ H₀ ψ₀ H ψ n hn card ht hm hnear hgood hU hun J hj hr0 hm0
          J₁ hj1 hr1 hm1 blocks =>
    exact (to_target_data (source F) u U τ ρ H₀ ψ₀ H ψ n q hn hd hs card ht hm hnear hgood
      hU hun J hj hr0 hm0 F.Pk.core.cols.toIndefData F.Pk.core.cols.h0 F.eRR F.hRR.lat
      F.hRR.metric J₁ hj1 hr1 hm1 (fun w => congrFun F.Pk.core.extra.level.1 w)
      (fun t ht => (blocks t ht).shared)).1

theorem joint (F : DivisionPackageFace Rw C e)
    (h : (Rw.fc Rw.Zs).Z.la = lam0 D) (geo : Geometry F) (hr : D.RRFull) :
    ClassMaps D (source F).p (F.inp D.u₀).Q (lam0 D) ∧
    PassageAt D (atBase (source F)) (lam0 D) ((source F).p.muCC + 1 + lam0 D) ∧
    ∀ u, (source F).p.muCC + 1 + lam0 D ≤ limitAt L C e u := by
  let p := packet F h
  have maps := geo.maps p.Q p.nonneg p.small
  exact ⟨maps,point_passage p hr maps⟩

#print axioms Geometry.maps
#print axioms joint
end Face
end Cyrilumi.Transfert
end

/-!
CYRILUMI · Des faces de référence à la division recentrée
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On fixe un seul exposant supérieur pour les faces de toute la famille.
Les autres conditions de sélection sont des entrées distinctes.
-/
noncomputable section
namespace Cyrilumi.Transfert.Face
open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

variable {eps : ℝ} {D : D7}

theorem pass_of_max {t p : ℝ} (hr : D.RRFull)
    (hmax : D.div.RR.muMax ≤ t) (hd : D.div.RR.muDual ≤ p) : PassageAt D t 0 p := by
  obtain ⟨hl,hh,_⟩ := place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X
    D.div_good.1 D.div.RR.L hr.1
  unfold PassageAt avgExcess positiveTotal
  rw [sub_zero,← excess_step_eq _ _ hl]
  by_cases hn : D.div.RR.L = ⊥
  · have hz : rkK D.div.RR.L = 0 := by rw [hn]; simp [rkK]
    rw [hz,mul_zero] at hh
    have hdim : rDim (realize D.div.RR.b D.div.RR.X) D.div.RR.L = 0 := by
      unfold rDim
      rw [hh]
      simp
    rw [hdim,div_zero,add_zero]
    exact hd
  have ext := polygon_extreme_slopes _ _ _ _ _ hl hn
  change muMaxDef D.div.RR.b D.div.RR.X D.div.RR.L ≤ t at hmax
  rw [frameB_muMaxDef] at hmax
  rw [sum_eq_zero (fun j _ => max_eq_right (sub_nonpos.mpr
      (by linarith only [(ext.1 j).2,hmax]))),zero_div,add_zero]
  exact hd

/-- Une face à chaque point, avec les normalisations de la famille.
La borne supérieure sur CHp suffit. -/
def FacesOn (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∃ (Rw : DivisionRowsFace (Fm.L x i))
    (F : DivisionPackageFace Rw C e), F.CHp ≤ A ∧
    (Rw.fc Rw.Zs).Z.la = lam0 (Fm.D x i) ∧ (Rw.fc Rw.Zs).Z.x = x ∧
    (Rw.fc Rw.Zs).Z.b = (Fm.L x i).sc.b ∧ meanLog Rw.what₂.κ = kappaAt Fm x i

theorem absorb {x a A b l : ℝ} (hx : 2 ≤ x) (hb : 0 ≤ b) (ha : a ≤ A)
    (hl : 28 * l ≤ b) :
    x ^ a * b + 14 * l ≤ x ^ (max A 0 + 1) * b := by
  have hx1 : 1 ≤ x := by linarith
  have hm := Real.one_le_rpow hx1 (le_max_right A 0)
  have he := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hx1 (ha.trans (le_max_left A 0))) hb
  have hm' := mul_le_mul_of_nonneg_right hm hb
  have hv := mul_le_mul_of_nonneg_left hx (mul_nonneg (zero_le_one.trans hm) hb)
  rw [Real.rpow_add_one (by linarith : x ≠ 0)]
  linarith only [hm',he,hv,hl,hb]

theorem from_faces (Fm : FamP eps) {A e H : ℝ} (six : PiecesOn Fm e)
    (faces : FacesOn Fm A e) (margin : max (max A 0 + 1) (scalePower Fm.Ct) + 1 ≤ H) :
    BaseDivision Fm e H ∧ FixedDivision Fm e H := by
  suffices hh : BaseDivision Fm e H from ⟨hh,fixed_of_base Fm hh⟩
  obtain ⟨C₃,r,hs⟩ := six
  obtain ⟨C,q,hf⟩ := faces
  obtain ⟨b,hb⟩ := common_scale_strong Fm A
  refine ⟨max A 0 + 1,max C₃ C,max (max r q) (max b 2),margin,fun x hx i => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx1,hw⟩ := hb x hx.2.1
  obtain ⟨inc,hm⟩ := merge_constants (Fm.sizes x hx1 i) C₃ C e
  have h6 := hs x hx.1.1 i
  obtain ⟨Rw,F,ha,hl,he,hb',hk⟩ := hf x hx.1.2 i
  obtain ⟨ht,hd,hlim⟩ := bounds F hl
  rw [base_eq F,he,hb',hk] at ht
  have hstep := absorb (b := (Fm.L x i).sc.b) hx.2.2 (Real.exp_pos _).le ha (hw i).2
  refine ⟨inc h6,0,_,le_rfl,pass_of_max h6.2.2.2.1 ?_ hd,fun u => (hlim u).trans (hm u)⟩
  unfold baseCut
  linarith only [ht,hstep]

#print axioms pass_of_max
#print axioms absorb
#print axioms from_faces
end Cyrilumi.Transfert.Face
end

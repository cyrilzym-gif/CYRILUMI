import CyrilumiMargePrix

/-!
CYRILUMI · Quand le prix de base se réduit à la pente moyenne
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On utilise les pentes extrêmes de la formalisation Alpöge et Claude,
ab0b7522, et la normalisation 2 * pente + constante de corps.
Cette preuve concerne la base IndefSide, avant transfert vers le réseau cible.
-/
open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

noncomputable section
namespace Cyrilumi.Cotes.Representations
variable {eps : ℝ} {D : D7} {L : SizeData₂ D}

/-- Le coût commun est égal à la pente moyenne de la base duale
exactement quand la pente maximale de la base ne dépasse pas le seuil. -/
theorem no_loss_iff (S : SourceAt D) (wf : S.df.WF) (t : ℝ) :
    jointCost S.p t = S.p.muCC ↔ S.p.muMaxRR ≤ t := by
  let b := Pi.basisFun D.what₂.LL (Fin S.p.D)
  obtain ⟨hA,_,hr⟩ := side_full S.p lattice_gluing wf
  obtain ⟨hL,hR,_⟩ := place_lattice_structure _ _ _ b S.p.XE S.p.frames.1 S.p.RR hA
  have hn : S.p.RR ≠ ⊥ := by
    intro he
    have hz : rkK S.p.RR = 0 := by rw [he]; simp [rkK]
    rw [hz,mul_zero] at hR
    unfold rDim at hr
    rw [hR] at hr
    simp at hr
  have ext := polygon_extreme_slopes _ _ _ _ _ hL hn
  unfold jointCost avgExcess positiveTotal
  rw [← excess_step_eq _ _ hL]
  change _ ↔ muMaxDef b S.p.XE S.p.RR ≤ t
  rw [frameB_muMaxDef]
  constructor
  · intro eq
    have hz := add_left_cancel (eq.trans (add_zero S.p.muCC).symm)
    have hsum := (div_eq_zero_iff.mp hz).resolve_right hr.ne'
    obtain ⟨j,hj⟩ := ext.2.1
    have hall := (sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp hsum
    have h := (le_max_left _ _).trans (hall j (mem_univ _)).le
    rw [hj] at h
    exact sub_nonpos.mp h
  · intro ht
    rw [sum_eq_zero (fun j _ => max_eq_right (sub_nonpos.mpr
      (by linarith only [(ext.1 j).2,ht]))),zero_div,add_zero]

/-- Un test sur le réseau de base qui garde le même témoin pour les
applications, les deux inégalités de pente et tous les mots. -/
def BaseCell (L : SizeData₂ D) (S : SourceAt D) (t C e : ℝ) : Prop :=
  S.p.muMaxRR ≤ t ∧ ∀ j, S.p.muCC + 1 + lam0 D ≤ limitAt L C e j

theorem price_from_cell (R : Rule) (L : SizeData₂ D) (t C e : ℝ)
    (bounds : ∀ S, Admitted R L S → BaseCell L S t C e) :
    PriceTest R L t C e := by
  intro S hs
  obtain ⟨hm,hc⟩ := bounds S hs
  obtain ⟨j,hj,_⟩ := worst L
  refine ⟨j,hj,t,le_rfl,?_⟩
  rw [(no_loss_iff S hs.2.1 t).mpr hm]
  exact hc j

theorem prices_from_cells (R : Rule) (Fm : FamP eps) (A e : ℝ)
    (h : ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∀ S, Admitted R (Fm.L x i) S →
      BaseCell (Fm.L x i) S (baseCut Fm x i A) C e) : PricesOn R Fm A e := by
  obtain ⟨C,x₀,hc⟩ := h
  exact ⟨C,x₀,fun x hx i => price_from_cell _ _ _ _ _ (hc x hx i)⟩

/-- Une seule réalisation par point suffit si on garde ensemble ses données.
Aucune estimation sur tous les autres réseaux n'est nécessaire ici. -/
theorem aligned_from_cell {t C₃ C₉ e : ℝ} (hs : SizesAt L) (six : SixPieces L C₃ e)
    (S : SourceAt D) (wf : S.df.WF) (maps : ClassMaps D S.p (3 * L.sc.b ^ 8) (lam0 D))
    (bounds : BaseCell L S t C₉ e) : Aligned L t (max C₃ C₉) e := by
  obtain ⟨h₃,h₉⟩ := merge_constants hs C₃ C₉ e
  refine ⟨h₃ six,S.bs,S.df,S.n,S.p,wf,maps,fun j => ?_⟩
  rw [(no_loss_iff S wf t).mpr bounds.1]
  exact (bounds.2 j).trans (h₉ j)

#print axioms no_loss_iff
#print axioms price_from_cell
#print axioms prices_from_cells
#print axioms aligned_from_cell
end Cyrilumi.Cotes.Representations
end

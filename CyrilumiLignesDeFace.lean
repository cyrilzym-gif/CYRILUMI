import CyrilumiTransfertDeFace

/-!
CYRILUMI · Retrouver la pente de base après effacement du témoin
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On sépare l'exposant du paquet primitif de celui de la face de division.
Le réseau de base est identifié par hZs et hRows dans la même donnée Rw.
Définitions de référence, Alpöge et Claude, ab0b7522.
-/
noncomputable section
namespace Cyrilumi.Transfert.Face
open NumberField Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee

variable {eps : ℝ} {D : D7} {L : SizeData₂ D} {Rw : DivisionRowsFace L} {C e A : ℝ}

/-- Un paquet primitif sur les mêmes lignes, sans données de division par mot. -/
def BaseAt (Rw : DivisionRowsFace L) (a : ℝ) : Prop :=
  ∃ (c : ℝ) (cf : ConvFace Rw.Bs) (P : IndefPkgR Rw.Am Rw.fc cf c a),
    P.Zs = Rw.Zs ∧ HEq P.core.base.toIndefRows Rw.what₂

theorem rows_eq {z z' : DefSub Rw.Am}
    {a : IndefRows (Rw.fc z).Df0} {b : IndefRows (Rw.fc z').Df0}
    (hz : z = z') (hr : HEq a b) :
    a.muMaxRR = b.muMaxRR ∧ a.muCC = b.muCC ∧ a.κ = b.κ := by
  subst z'
  rw [eq_of_heq hr]
  exact ⟨rfl,rfl,rfl⟩

theorem BaseAt.sharp (h : BaseAt Rw A) :
    Rw.what₂.muMaxRR ≤ (Rw.fc Rw.Zs).Z.x ^ A * (Rw.fc Rw.Zs).Z.b - meanLog Rw.what₂.κ := by
  obtain ⟨c,cf,P,hz,hr⟩ := h
  obtain ⟨hm,_,hk⟩ := rows_eq (Rw := Rw) hz hr
  have ht := P.core.extra.fun0
  change P.core.base.toIndefRows.muMaxRR ≤ (Rw.fc P.Zs).Z.x ^ A * (Rw.fc P.Zs).Z.b -
    meanLog P.core.base.toIndefRows.κ at ht
  rw [hm,hk,hz] at ht
  exact ht

theorem common_values (F : DivisionPackageFace Rw C e) :
    (source F).p.muMaxRR = Rw.what₂.muMaxRR ∧
    (source F).p.muCC = Rw.what₂.muCC ∧ (source F).p.κ = Rw.what₂.κ :=
  rows_eq (Rw := Rw) F.hZs F.hRows

/-- La capacité de F sert au dual. La pente maximale peut être testée à
un autre seuil sur les mêmes lignes. Aucune comparaison des exposants. -/
theorem reuse (F : DivisionPackageFace Rw C e) (h : BaseAt Rw A)
    (hl : (Rw.fc Rw.Zs).Z.la = lam0 D) :
    D.div.RR.muMax ≤ (Rw.fc Rw.Zs).Z.x ^ A * (Rw.fc Rw.Zs).Z.b -
      meanLog Rw.what₂.κ + 14 * lam0 D ∧
    D.div.RR.muDual ≤ Rw.what₂.muCC + 1 + 28 * lam0 D ∧
    ∀ u, Rw.what₂.muCC + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  let p := packet F hl
  have hde : (source F).n.de ≤ 1 / 3 := by
    have hh := mul_le_mul_of_nonneg_left p.one p.nonneg
    linarith only [hh,p.small]
  obtain ⟨hm,hc,_⟩ := common_values F
  have hbase := hm.le.trans h.sharp
  have ht := (F.Pk.core.extra.passage p.nonneg hde _ hbase).1
  change F.Pk.core.cols.muMaxRR ≤ (Rw.fc Rw.Zs).Z.x ^ A * (Rw.fc Rw.Zs).Z.b -
    meanLog Rw.what₂.κ + 14 * (source F).n.la at ht
  rw [(target_identifications F).1,p.la] at ht
  rw [← hc]
  exact ⟨ht,(bounds F hl).2⟩

/-- Le témoin de Nonempty est arbitraire, la ligne et son coût sont fixés. -/
theorem of_nonempty (hF : Nonempty (DivisionPackageFace Rw C e)) (h : BaseAt Rw A)
    (hl : (Rw.fc Rw.Zs).Z.la = lam0 D) :
    D.div.RR.muMax ≤ (Rw.fc Rw.Zs).Z.x ^ A * (Rw.fc Rw.Zs).Z.b -
      meanLog Rw.what₂.κ + 14 * lam0 D ∧
    D.div.RR.muDual ≤ Rw.what₂.muCC + 1 + 28 * lam0 D ∧
    ∀ u, Rw.what₂.muCC + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  obtain ⟨F⟩ := hF
  exact reuse F h hl

def CommonRowsOn (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∃ Rw : DivisionRowsFace (Fm.L x i),
    Nonempty (DivisionPackageFace Rw C e) ∧ BaseAt Rw A ∧
    (Rw.fc Rw.Zs).Z.la = lam0 (Fm.D x i) ∧ (Rw.fc Rw.Zs).Z.x = x ∧
    (Rw.fc Rw.Zs).Z.b = (Fm.L x i).sc.b ∧ meanLog Rw.what₂.κ = kappaAt Fm x i

theorem from_common_rows (Fm : FamP eps) {H : ℝ} (six : PiecesOn Fm e)
    (faces : CommonRowsOn Fm A e) (margin : max (max A 0 + 1) (scalePower Fm.Ct) + 1 ≤ H) :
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
  obtain ⟨Rw,hF,hA,hl,he,hb',hk⟩ := hf x hx.1.2 i
  obtain ⟨ht,hd,hlim⟩ := of_nonempty hF hA hl
  rw [he,hb',hk] at ht
  have hstep := absorb (b := (Fm.L x i).sc.b) hx.2.2 (Real.exp_pos _).le (le_refl A) (hw i).2
  refine ⟨inc h6,0,_,le_rfl,pass_of_max h6.2.2.2.1 ?_ hd,fun u => (hlim u).trans (hm u)⟩
  unfold baseCut
  linarith only [ht,hstep]

#print axioms rows_eq
#print axioms BaseAt.sharp
#print axioms common_values
#print axioms reuse
#print axioms of_nonempty
#print axioms from_common_rows
end Cyrilumi.Transfert.Face
end

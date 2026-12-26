import PentesReference

/-!
CYRILUMI · Des données de la face de référence aux deux pentes
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les définitions DivisionPackageFace, RecNums et IndefCoreR proviennent
de la révision ab0b7522 de la formalisation Alpöge et Claude.
Le constructeur de la face n'est pas supposé fixer l'exposant CHp.
-/
noncomputable section
namespace Cyrilumi.Transfert.Face
open NumberField Module IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.MainNotions.PrimeDegreeVariant (frg)
open Formalism.MainNotions.DIV.HookProducts
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee

variable {D : D7} {L : SizeData₂ D} {Rw : DivisionRowsFace L} {C e : ℝ}
    (F : DivisionPackageFace Rw C e)

def source : SourceAt D :=
  ⟨Rw.Bs,(Rw.fc F.Pk.Zs).Df0,(Rw.fc F.Pk.Zs).Z.num F.Cp F.CHp,F.Pk.core.base⟩

theorem regular : (source F).df.WF := by
  change (Rw.fc F.Pk.Zs).Df0.WF
  rw [F.hZs]
  exact Rw.wf0

theorem mean_eq : meanLog (source F).p.κ = meanLog Rw.what₂.κ := by
  have aux : ∀ {z z' : DefSub Rw.Am} {a : IndefRows (Rw.fc z).Df0}
      {b : IndefRows (Rw.fc z').Df0}, z = z' → HEq a b → a.κ = b.κ := by
    intro z z' a b hz hr
    subst z'
    rw [eq_of_heq hr]
  exact congrArg meanLog (aux F.hZs F.hRows)

theorem base_eq : atBase (source F) =
    (Rw.fc Rw.Zs).Z.x ^ F.CHp * (Rw.fc Rw.Zs).Z.b - meanLog Rw.what₂.κ := by
  unfold atBase
  rw [mean_eq]
  change (Rw.fc F.Pk.Zs).Z.x ^ F.CHp * (Rw.fc F.Pk.Zs).Z.b - _ = _
  rw [F.hZs]

theorem dispersion : (source F).n.de = (Rw.fc Rw.Zs).Z.de := by
  change (Rw.fc F.Pk.Zs).Z.de = _
  rw [F.hZs]

theorem log_eq : (source F).n.la = (Rw.fc Rw.Zs).Z.la := by
  change (Rw.fc F.Pk.Zs).Z.la = _
  rw [F.hZs]

def places (u : D.what₂.Word) : Places (source F) :=
  let I := F.inp u
  ⟨⟨F.Pk.core.extra.untw,I.eb,I.heb,I.Sy,I.Sy_tw,I.G0⟩,
    I.LG,I.E3,I.E2,I.gy,I.ηy,I.bi,I.bLG,I.biv,I.borderedMinorImage,I.twisted_third_sum_le⟩

def row (u : D.what₂.Word) : WordData L (source F) C e u := by
  let I := F.inp u
  let R := F.R u
  refine ⟨places F u,∑ j, ∑ ρ, R.pq j * R.w j ρ * R.logOm,
    I.El3,R.errB,R.C0,R.m,R.lam0,R.hu,R.rhs,I.L3main,I.errB,
    R.divIneq,I.constant_ge_twenty_eight,R.p14,I.la_le,?_,F.rhs u⟩
  change (F.R u).hu - meanLog F.Pk.core.base.κ = D.div.h u
  rw [F.Pk.core.extra.level.2.1]
  exact F.hTie u

def packet (h : (Rw.fc Rw.Zs).Z.la = lam0 D) : Packet L (source F) C e :=
  let I := F.inp D.u₀
  ⟨regular F,(log_eq F).trans h,F.foTie,F.Pk.core.extra.fun0,row F,
    I.Q,I.Q1,I.de0,I.deQ,I.Qb⟩

theorem target_identifications :
    F.Pk.core.cols.muMaxRR = D.div.RR.muMax ∧ F.Pk.core.cols.muCC = D.div.RR.muDual :=
  ⟨FunSharp.muMax_tie D.div.RR _ _ F.eRR F.hRR.lat F.hRR.metric,
   RBTie.muDual_tie D.div.RR _ _ F.eRR F.hRR.lat F.hRR.metric D.div_good.1 F.Pk.core.cols.frames⟩

theorem bounds (h : (Rw.fc Rw.Zs).Z.la = lam0 D) :
    D.div.RR.muMax ≤ atBase (source F) + 14 * lam0 D ∧
    D.div.RR.muDual ≤ (source F).p.muCC + 1 + 28 * lam0 D ∧
    ∀ u, (source F).p.muCC + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  let S := source F
  let p := packet F h
  have hlo : 0 ≤ S.n.de := p.nonneg
  have hsmall : 3 * S.n.de * p.Q ≤ 1 := p.small
  have hde : S.n.de ≤ 1 / 3 := by
    have hh := mul_le_mul_of_nonneg_left p.one hlo
    linarith only [hh,hsmall]
  obtain ⟨hcost,hroom,hprice⟩ := point_bounds p
  rw [hcost] at hroom
  have hq := (mul_le_mul_of_nonneg_left
    (show S.p.muCC + atBase S + 28 * lam0 D ≤ p.Q by
      rw [add_comm S.p.muCC]; exact hroom)
    (show 0 ≤ 3 * S.n.de by positivity)).trans hsmall
  obtain ⟨hmax,hdual⟩ := F.Pk.core.extra.passage hlo hde (atBase S) p.fun0
  have hi := target_identifications F
  rw [← hi.1, ← hi.2]
  change F.Pk.core.cols.muMaxRR ≤ atBase S + 14 * S.n.la at hmax
  change F.Pk.core.cols.muCC ≤ S.p.muCC +
    3 * S.n.de * (S.p.muCC + atBase S + 28 * S.n.la) + 28 * S.n.la at hdual
  have hl : S.n.la = lam0 D := p.la
  rw [hl] at hmax hdual
  refine ⟨hmax,?_,fun u => ?_⟩
  · exact hdual.trans (add_le_add (add_le_add le_rfl hq) le_rfl)
  · rw [← hcost]
    exact hprice u

#print axioms regular
#print axioms mean_eq
#print axioms base_eq
#print axioms dispersion
#print axioms log_eq
#print axioms places
#print axioms row
#print axioms packet
#print axioms target_identifications
#print axioms bounds
end Cyrilumi.Transfert.Face
end

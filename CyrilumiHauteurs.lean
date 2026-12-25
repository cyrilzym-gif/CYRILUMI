import CyrilumiLiaison
import Formalism.SharpRestriction.Divisibility.SlopeExcess.ConstRankBaseLePolyFourth

/-!
CYRILUMI · Les termes de la portée à partir des hypothèses des familles
Cyril Szymanski avec ChatGPT et Codex. Données de la formalisation Alpöge
et Claude (ab0b7522). On emploie directement les lemmes de taille et
de hauteur de ConstRankBaseLePolyFourth. L'argument de sommation de
l'erreur s'inspire de GaugeFormBoundOfUniformSize.negEe_le.
-/

open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.Portee

variable {D : D7} {L : SizeData₂ D}

/-- La borne déjà demandée dans SlopesM_at suffit pour le premier terme. -/
theorem source_bound (sizes : SizesAt L) {C : ℝ} (hc : 0 ≤ C)
    (hx : max 9 (4*C) ≤ L.sc.x) (hs : SlopesM_at L C) (u : D.what₂.Word) :
    ((D.fm u).lat 0).muMax ≤ L.sc.x ^ (3 * (max L.Ct 5 + 3) + 1) * L.sc.b := by
  have hn := sizes.1
  have hk := sizes.2.2.1
  have hq := sizes.2.2.2.2.2.2.1
  have ht := sizes.2.2.2.2.2.2.2.1
  have hP : 0 ≤ szPol L := zero_le_one.trans (one_le_szPol L)
  have ht' := TT_le ht
  have ha := a_le L hk
  have ha0 := a_nonneg L
  have hl := La_bounds hn hk hq
  have hb : 0 ≤ L.sc.b := zero_le_one.trans (one_le_b L)
  have h := bPol_le sizes (4*C) 3 hx
  push_cast at h
  calc ((D.fm u).lat 0).muMax ≤ C * D.host.TT.card * L.sc.a * L.La := (hs u).2
       _ ≤ C * szPol L * (szPol L * L.sc.b) * (4 * szPol L) :=
         mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht' hc) ha ha0
           (by positivity)) hl.2 hl.1 (by positivity)
       _ = (4*C) * szPol L ^ 3 * L.sc.b := by ring
       _ ≤ _ := h

/-- La sixième clause de division suffit. Le produit des deux entiers
a un logarithme positif ou nul, avec log 0 = 0 dans Lean. -/
def LocalError (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u, ∀ j ∈ SizeData₂.lifts D, |(∑ w ∈ L.supp, SizeData₂.sz w (L.E u j w)) -
    (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ))| ≤ C * L.B0

theorem error_bound {C : ℝ} (he : LocalError L C) (u : D.what₂.Word) :
    -L.Ee u ≤ C * D.R.m * L.B0 := by
  have hp : 0 ≤ (∑ t : D.host.TT, (L.aT t : ℝ)) *
      Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) := by
    refine mul_nonneg (sum_nonneg fun t _ => ?_) ?_
    · exact (a_nonneg L).trans (L.aT_win t).1
    · rw [← Nat.cast_mul]
      rcases Nat.eq_zero_or_pos (D.host.g 0 * D.host.g 1) with hz | hz
      · simp [hz]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr hz)
  have hj : ∀ j ∈ SizeData₂.lifts D,
      -(C * L.B0) ≤ ∑ w ∈ L.supp, SizeData₂.sz w (L.E u j w) := by
    intro j h
    linarith only [hp, (abs_le.mp (he u j h)).1]
  have hsum := sum_le_sum hj
  rw [sum_const, nsmul_eq_mul] at hsum
  have hcard : ((SizeData₂.lifts D).card : ℝ) = D.R.m := by
    rw [SizeData₂.lifts, Nat.card_Icc]
    simp
  rw [hcard] at hsum
  change -(∑ j ∈ SizeData₂.lifts D, ∑ w ∈ L.supp, SizeData₂.sz w (L.E u j w)) ≤ _
  linarith only [hsum]

def scalePower (Ct : ℝ) := 9 * (max Ct 5 + 3) + 1

/-- Sept contributions, y compris le seuil de la base. -/
theorem seven {x b E CH : ℝ} (hx : 9 ≤ x) (hb : 0 ≤ b) (he : E+1 ≤ CH) :
    7 * (x ^ E * b) ≤ x ^ CH * b := by
  have hx0 : 0 < x := by linarith
  calc 7 * (x ^ E * b) ≤ x * (x ^ E * b) :=
         mul_le_mul_of_nonneg_right (by linarith) (by positivity)
       _ = x ^ (E + 1) * b := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
       _ ≤ _ := mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hb

#print axioms source_bound
#print axioms error_bound
#print axioms seven
end Cyrilumi.Portee
end

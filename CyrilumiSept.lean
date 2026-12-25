import CyrilumiHauteurs

/-!
CYRILUMI · Portée uniforme pour les familles, à partir de sept termes
Cyril Szymanski avec ChatGPT et Codex. Les lemmes arithmétiques sur
les hauteurs et les définitions de familles sont ceux de la formalisation
Alpöge et Claude, ab0b7522. Les deux bornes de jauge sont isolées pour
permettre de contrôler les dépendances exactes.
-/
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.MainNotions.DIV.Proofs
open Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.Portee

variable {eps : ℝ} (Fm : FamP eps)

def kappaAt (x : ℝ) (i : Fm.Ix x) :=
  DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))

def baseCut (x : ℝ) (i : Fm.Ix x) (A : ℝ) : ℝ :=
  x ^ A * (Fm.L x i).sc.b - kappaAt Fm x i

def Reach (C A CH : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
    ∀ H : ℝ, 0 ≤ H → ∀ u : (Fm.D x i).what₂.Word,
      sourceValue (Fm.D x i) u - x ^ CH * (Fm.L x i).sc.b ≤ H - baseCut Fm x i A

/-- On distingue les deux estimations sur les termes de jauge,
qui ne dépendent pas du mot choisi. -/
def Gauges : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x,
    (Fm.L x i).Ga ≤ x ^ (4 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b ∧
    (Fm.L x i).Fo ≤ x ^ scalePower Fm.Ct * (Fm.L x i).sc.b

/-- Le majorant est commun aux mots et ne fait intervenir ni CH ni le réseau
de lignes. Il s'applique pour chaque constante d'erreur locale fixée. -/
def SourceBound (C : ℝ) : Prop :=
  ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
    ∀ u : (Fm.D x i).what₂.Word,
      sourceValue (Fm.D x i) u - kappaAt Fm x i ≤
        6 * (x ^ scalePower Fm.Ct * (Fm.L x i).sc.b)

set_option maxHeartbeats 8000000 in
theorem source_of_gauges {C : ℝ}
    (ht : TuSize Fm) (hm : SlopesMF Fm) (hn : SlopesNF Fm)
    (hl : LatF Fm) (hg : Gauges Fm) : SourceBound Fm C := by
  obtain ⟨Cm, xm, hcm, hm⟩ := hm
  obtain ⟨Cn, xn, _, hn⟩ := hn
  obtain ⟨xl, hl⟩ := hl
  obtain ⟨xg, hg⟩ := hg
  obtain ⟨xd, hd⟩ := hExpl6_lower_pow Fm ht
  refine ⟨max (max (max xm xn) (max xl xg))
    (max (max xd (Fm.x1+1)) (max (max 9 (4*Cm)) (max Cn C))), ?_⟩
  intro x hx i herr u
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxm,hxn⟩,hxl,hxg⟩,⟨hxd,hx1⟩,⟨hx9,hxm'⟩,hxn',hxc⟩ := hx
  have hx1' : Fm.x1 < x := by linarith only [hx1]
  have hsc := Fm.L_x x i hx1'
  have sizes := Fm.sizes x hx1' i
  have hx2 : 2 ≤ (Fm.L x i).sc.x := by rw [hsc]; linarith only [hx9]
  have hb : 0 ≤ (Fm.L x i).sc.b := (Real.exp_pos _).le
  have hm' := source_bound sizes hcm (by rw [hsc]; exact max_le hx9 hxm') (hm x hxm i) u
  rw [hsc, Fm.Ct_eq] at hm'
  have herror := (error_bound herr u).trans (rank_cost sizes.1 sizes.2.1 hx2
    (by rw [hsc]; exact hxc))
  have hrank := rank_cost (C := Cn) sizes.1 sizes.2.1 hx2
    (by rw [hsc]; exact hxn')
  rw [hsc] at herror hrank
  obtain ⟨hga,hfo⟩ := hg x hxg hx1' i
  have hheight := hd x hxd hx1' i u
  rw [← Fm.h_eq x hx1' i u] at hheight
  let E := scalePower Fm.Ct
  have he : 9 * (max Fm.Ct 5 + 3) + 1 ≤ E := le_rfl
  have h5 : 5 ≤ max Fm.Ct 5 := le_max_right _ _
  have h8 : 8 ≤ E := by linarith only [he,h5]
  have h3 : 3 * (max Fm.Ct 5 + 3) + 1 ≤ E := by linarith only [he,h5]
  have h4 : 4 * (max Fm.Ct 5 + 3) + 1 ≤ E := by linarith only [he,h5]
  have r {a : ℝ} (ha : a ≤ E) : x ^ a * (Fm.L x i).sc.b ≤ x ^ E * (Fm.L x i).sc.b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx9]) ha) hb
  have hs := ((hl x hxl i).1 u).2
  have hn' := (hn x hxn i u).1
  unfold kappaAt sourceValue
  linarith only [hs, hn', hm'.trans (r h3), hga.trans (r h4), hfo.trans (r he),
    herror.trans (r h8), hrank.trans (r h8), hheight.trans (r he)]

/-- Le pas d'exposant supplémentaire absorbe les six contributions et
le seuil de la base. Il suffit que le décalage de transport soit positif ou nul. -/
theorem reach_of_source {C A CH : ℝ}
    (hexp : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (hs : SourceBound Fm C) : Reach Fm C A CH := by
  obtain ⟨x0, hs⟩ := hs
  refine ⟨max x0 9, fun x hx i herr H hH u => ?_⟩
  have hx9 := le_of_max_le_right hx
  have hu := hs x (le_of_max_le_left hx) i herr u
  have hb : 0 ≤ (Fm.L x i).sc.b := (Real.exp_pos _).le
  let E := max A (scalePower Fm.Ct)
  have r {a : ℝ} (ha : a ≤ E) : x ^ a * (Fm.L x i).sc.b ≤ x ^ E * (Fm.L x i).sc.b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx9]) ha) hb
  have h7 : 7 * (x ^ E * (Fm.L x i).sc.b) ≤ x ^ CH * (Fm.L x i).sc.b :=
    seven hx9 hb hexp
  unfold baseCut
  linarith only [hu, h7, hH, r (le_max_left A (scalePower Fm.Ct)),
    r (le_max_right A (scalePower Fm.Ct))]

#print axioms source_of_gauges
#print axioms reach_of_source
end Cyrilumi.Portee
end

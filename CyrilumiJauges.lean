import CyrilumiOrigine
import AmontGa

/-!
CYRILUMI · Suppression des hypothèses supplémentaires de portée
Cyril Szymanski avec ChatGPT et Codex. AmontGa est produit localement
par extraire_jauges.py à partir des sources d'Alpöge et Claude, ab0b7522.
Les lemmes ga_pow et fo_pow proviennent de ces sources.
-/
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.MainNotions.DIV.HookProducts
open Cyrilumi.Paliers Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.Portee

variable {eps : ℝ} (Fm : FamP eps)

theorem gauges_of_family : Gauges Fm := by
  obtain ⟨xg,hg⟩ := Row4.ga_pow Fm
  obtain ⟨xf,hf⟩ := HookProductWeightBounds.fo_pow Fm
  exact ⟨max xg xf, fun x hx hx1 i =>
    ⟨hg x (le_of_max_le_left hx) hx1 i, hf x (le_of_max_le_right hx) hx1 i⟩⟩

/-- La borne commune de source utilise exactement les conditions de
taille de T, de pentes de M et N, de réseaux et l'erreur locale. -/
theorem source_of_family (C : ℝ) (ht : TuSize Fm)
    (hm : SlopesMF Fm) (hn : SlopesNF Fm) (hl : LatF Fm) : SourceBound Fm C :=
  source_of_gauges Fm ht hm hn hl (gauges_of_family Fm)

theorem reach_of_family (C : ℝ) {A CH : ℝ}
    (hexp : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (ht : TuSize Fm) (hm : SlopesMF Fm) (hn : SlopesNF Fm) (hl : LatF Fm) :
    Reach Fm C A CH :=
  reach_of_source Fm hexp (source_of_family Fm C ht hm hn hl)

/-- La vérification du prix reste à faire. La portée est ici déduite des
mêmes bornes de famille, sans information sur la pente maximale de RR. -/
theorem uniform_test (C : ℝ) (ht : TuSize Fm)
    (hm : SlopesMF Fm) (hn : SlopesNF Fm) (hl : LatF Fm) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
      (Fm.D x i).RRFull → ∀ CH : ℝ, ∀ limits : (Fm.D x i).what₂.Word → ℝ,
      (∀ j, (Fm.D x i).div.RR.muDual + quotientCost (Fm.D x i) (cutoff Fm x i CH) 0 ≤
        limits j) → StepCheck (Fm.D x i) limits (x ^ CH * (Fm.L x i).sc.b) :=
  step_of_source Fm (source_of_family Fm C ht hm hn hl)

#print axioms gauges_of_family
#print axioms source_of_family
#print axioms reach_of_family
#print axioms uniform_test
end Cyrilumi.Portee
end

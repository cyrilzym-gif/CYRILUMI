import CyrilumiSept

/-!
CYRILUMI · Un seuil indépendant du mot pour la division renforcée
Cyril Szymanski avec ChatGPT et Codex. Les données de familles proviennent
de la formalisation Alpöge et Claude, ab0b7522. Le test calculé ici est
suffisant pour StepCheck. La réciproque ne fait pas partie de l'énoncé.
-/
open Formalism.BasicNotions Formalism.MainNotions
open Cyrilumi.Paliers Cyrilumi.QuotientHN Cyrilumi.Blocs
noncomputable section
namespace Cyrilumi.Portee

variable {eps : ℝ} (Fm : FamP eps)

def cutoff (x : ℝ) (i : Fm.Ix x) (CH : ℝ) : ℝ :=
  kappaAt Fm x i + 6 * (x ^ scalePower Fm.Ct * (Fm.L x i).sc.b) -
    x ^ CH * (Fm.L x i).sc.b

/-- La borne de source seule fixe d, avant tout choix d'un seuil de
comparaison sur la base. On peut employer CH quelconque dans cette étape. -/
theorem step_of_source {C : ℝ} (hs : SourceBound Fm C) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, LocalError (Fm.L x i) C →
      (Fm.D x i).RRFull → ∀ CH : ℝ, ∀ limits : (Fm.D x i).what₂.Word → ℝ,
      (∀ j, (Fm.D x i).div.RR.muDual + quotientCost (Fm.D x i) (cutoff Fm x i CH) 0 ≤
        limits j) → StepCheck (Fm.D x i) limits (x ^ CH * (Fm.L x i).sc.b) := by
  obtain ⟨x0,h⟩ := hs
  refine ⟨x0,fun x hx i herr hRR CH limits hp => ?_⟩
  apply (step_check_iff _ _ _ hRR).mpr
  obtain ⟨u⟩ := (inferInstance : Nonempty (Fm.D x i).what₂.Word)
  refine ⟨cutoff Fm x i CH,⟨u,?_⟩,hp⟩
  unfold cutoff
  linarith only [h x hx i herr u]

theorem cutoff_le {x A CH H : ℝ} (i : Fm.Ix x) (hx : 9 ≤ x)
    (he : max A (scalePower Fm.Ct) + 1 ≤ CH) (hh : 0 ≤ H) :
    cutoff Fm x i CH ≤ H - baseCut Fm x i A := by
  have hb : 0 ≤ (Fm.L x i).sc.b := (Real.exp_pos _).le
  let E := max A (scalePower Fm.Ct)
  have hr {a : ℝ} (ha : a ≤ E) : x ^ a * (Fm.L x i).sc.b ≤ x ^ E * (Fm.L x i).sc.b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) ha) hb
  have h7 : 7 * (x ^ E * (Fm.L x i).sc.b) ≤ x ^ CH * (Fm.L x i).sc.b :=
    seven hx hb he
  unfold cutoff baseCut
  linarith only [h7, hh, hr (le_max_left A (scalePower Fm.Ct)),
    hr (le_max_right A (scalePower Fm.Ct))]

/-- Le prix en ce seuil est borné par le montant commun du passage. -/
theorem price_of_passage {x A CH H p : ℝ} (i : Fm.Ix x)
    (hRR : (Fm.D x i).RRFull) (hx : 9 ≤ x)
    (he : max A (scalePower Fm.Ct) + 1 ≤ CH) (hh : 0 ≤ H)
    (hp : PassageAt (Fm.D x i) (baseCut Fm x i A) H p) :
    (Fm.D x i).div.RR.muDual + quotientCost (Fm.D x i) (cutoff Fm x i CH) 0 ≤ p := by
  refine le_trans (add_le_add_right (fee_mono _ hRR (cutoff_le Fm i hx he hh)) _) ?_
  rw [Cyrilumi.Paliers.cost_eq _ hRR, show (0:ℝ)-(H-baseCut Fm x i A) =
      baseCut Fm x i A-H by ring]
  exact hp

#print axioms step_of_source
#print axioms cutoff_le
#print axioms price_of_passage
end Cyrilumi.Portee
end

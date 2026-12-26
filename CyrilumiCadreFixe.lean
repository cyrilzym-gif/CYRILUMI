import CyrilumiCadreCommun

/-!
CYRILUMI · Récupération du seuil fixe à partir de la borne fonctionnelle
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
La formulation de SharpAtFamily est celle de closed_funSharp dans
SharpFunctions/FunTop, lignes 110–113, Alpöge et Claude, ab0b7522.
La borne, la division ordinaire et les conditions de rang restent des entrées.
-/
noncomputable section
namespace Cyrilumi.Cadre
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.Lnk
open Cyrilumi.Portee Cyrilumi.Cotes Cyrilumi.QuotientHN
variable {eps : ℝ} {D : D7} {L : SizeData₂ D} {C e H : ℝ}

def SharpAtFamily (Fm : FamP eps) (A : ℝ) : Prop :=
  ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ (_ : Fm.x1 < x) (i : Fm.Ix x),
    (Fm.D x i).div.RR.muMax + kappaAt Fm x i ≤
      (Fm.L x i).sc.x ^ A * (Fm.L x i).sc.b

theorem ordinary_parts (h : DivisionSansComparaison L C e) :
    SixPieces L C e ∧ ∀ j, D.div.RR.muDual ≤ limitAt L C e j := by
  obtain ⟨o,z,b,r,u,p,v⟩ := h
  refine ⟨⟨o,z,b,r,u,v⟩,fun j => ?_⟩
  unfold limitAt
  linarith only [p j]

/-- On n'utilise ici ni la comparaison de hauteurs entre mots, ni
l'inégalité historique qui mêle la source et la pente maximale. -/
theorem fixed_from_parts (Fm : FamP eps) {A : ℝ}
    (margin : max A (scalePower Fm.Ct) + 1 ≤ H)
    (div : ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, DivisionSansComparaison (Fm.L x i) C e)
    (sharp : SharpAtFamily Fm A) (lat : LatF Fm) :
    FixedDivision Fm e H ∧
    ∃ r : ℝ, ∀ x ≥ r, ∀ i : Fm.Ix x, quotientCost (Fm.D x i) (cutoff Fm x i H) 0 = 0 := by
  obtain ⟨C,a,ha⟩ := div
  obtain ⟨b,hb⟩ := sharp
  obtain ⟨c,hc⟩ := lat
  let r := max (max a b) (max c (max 9 (Fm.x1+1)))
  have hz : ∀ x ≥ r, ∀ i : Fm.Ix x, quotientCost (Fm.D x i) (cutoff Fm x i H) 0 = 0 := by
    intro x hx i
    simp only [r,max_le_iff] at hx
    have hx1 : Fm.x1 < x := by linarith only [hx.2.2.2]
    have hs := hb x hx.1.2 hx1 i
    rw [Fm.L_x x i hx1] at hs
    have ht := cutoff_le Fm i hx.2.2.1 margin (le_refl 0)
    unfold baseCut at ht
    exact quotient_zero_of_fifth _ _ _ (ha x hx.1.1 i).2.2.2.1 (hc x hx.2.1 i)
      (by linarith only [ht,hs])
  refine ⟨⟨C,r,?_⟩,r,hz⟩
  intro x hx i
  have hax : a ≤ x := le_of_max_le_left (le_of_max_le_left hx)
  obtain ⟨h6,hw⟩ := ordinary_parts (ha x hax i)
  refine ⟨h6,fun _ => hw,fun _ j => ?_⟩
  rw [hz x hx i,add_zero]
  exact hw j

theorem lat_from_inputs (Fm : FamP eps) {C₀ : ℝ} (pos : 0 < C₀)
    (sel : ChosenE Fm C₀ H) (spec : LinkS Fm C₀) (irr : LinkIRR Fm)
    (rank : NuFullF Fm ∧ J.MuRank Fm) (div : LinkDIV Fm e H) :
    LatF Fm := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cp,_⟩ := sel
  exact latF Fm div rank.1 rank.2 (rrRankF_of Fm e H C₀ pos spec cp irr div)

#print axioms ordinary_parts
#print axioms fixed_from_parts
#print axioms lat_from_inputs
end Cyrilumi.Cadre
end

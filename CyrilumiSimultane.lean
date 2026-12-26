import CyrilumiBaseCommune
import CyrilumiPrixEchelle
import CyrilumiVolumeCommun

/-!
CYRILUMI · Un mot extrémal et un seul seuil sur la famille
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On développe MAIN dans DataParams₂, formalisation Alpöge et Claude, ab0b7522.
Le mot est choisi avant les constantes C et e et avant le réseau de base.
Il peut dépendre de x et i. On ne suppose aucune unicité du maximum.
-/
noncomputable section
namespace Cyrilumi.Cotes.Representations
open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Cyrilumi.Portee Cyrilumi.Paliers
variable {eps : ℝ} {D : D7}

def wordScore (L : SizeData₂ D) (j : D.what₂.Word) : ℝ :=
  D.div.h j + (∑ u : D.host.TT, (L.aT u : ℝ)) * Real.log ((D.mem j).A.T : ℝ)

theorem score_identity (L : SizeData₂ D) (C e : ℝ) (j k : D.what₂.Word) :
    limitAt L C e j + wordScore L j = limitAt L C e k + wordScore L k := by
  unfold limitAt wordScore SizeData₂.MAIN
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem worst (L : SizeData₂ D) :
    ∃ j, (∀ k, wordScore L k ≤ wordScore L j) ∧
      ∀ (C e : ℝ) k, limitAt L C e j ≤ limitAt L C e k := by
  classical
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (wordScore L) univ_nonempty
  refine ⟨j,fun k => hj k (mem_univ _),?_⟩
  intro C e k
  linarith only [score_identity L C e j k,hj k (mem_univ _)]

/-- Le prix est équivalent à un test unique, même si on permet un seuil
d'essai plus bas que la coupure prescrite. -/
theorem one_test (L : SizeData₂ D) :
    ∃ j, (∀ k, wordScore L k ≤ wordScore L j) ∧
      ∀ (C e : ℝ) (f : ℝ → ℝ), Antitone f → ∀ t,
        (∀ k, f t ≤ limitAt L C e k) ↔ ∃ s ≤ t, f s ≤ limitAt L C e j := by
  obtain ⟨j,hj,hmin⟩ := worst L
  refine ⟨j,hj,fun C e f hf t => ⟨fun h => ⟨t,le_rfl,h j⟩,?_⟩⟩
  rintro ⟨s,hst,h⟩ k
  exact (hf hst).trans (h.trans (hmin C e k))

theorem fixed_of_aligned (Fm : FamP eps) (ht : TuSize Fm) {A C e CH x₀ : ℝ}
    (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (h : ∀ x ≥ x₀, ∀ i : Fm.Ix x, Aligned (Fm.L x i) (baseCut Fm x i A) C e) :
    FixedDivision Fm e CH := by
  obtain ⟨a,hs⟩ := common_scale Fm A
  obtain ⟨b,hb⟩ := limit_by_scale Fm ht C e
  refine fixed_of_base Fm ⟨A,C,max x₀ (max a b),ha,?_⟩
  intro x hx i
  simp only [max_le_iff] at hx
  obtain ⟨u,v,w⟩ := hx
  have al := h x u i
  refine ⟨al.1, aligned_passage al ?_⟩
  obtain ⟨j,_,_⟩ := worst (Fm.L x i)
  refine ⟨j,?_⟩
  unfold baseCut
  linarith only [((hs x v).2 i).1,hb x w i j,
    show (0 : ℝ) ≤ (Fm.L x i).sc.b ^ 8 by positivity]

open Formalism Formalism.HC Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits

theorem simultaneous (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    (Fm : FamP eps) (hp : 0 < eps) (he : eps < 1 / 52) (ht : TuSize Fm)
    {A C e CH x₄ x₃₉ : ℝ} (ha : max A (scalePower Fm.Ct) + 1 ≤ CH)
    (hv : ∀ x ≥ x₄, ∀ i : Fm.Ix x, VolumeAtTop (Fm.D x i))
    (h : ∀ x ≥ x₃₉, ∀ i : Fm.Ix x, Aligned (Fm.L x i) (baseCut Fm x i A) C e) :
    (∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
      Aggregate (Fm.D x i) (Fm.L x i).sc 0 ∧ Aligned (Fm.L x i) (baseCut Fm x i A) C e) ∧
      LevelPairFCyrilumi Fm ∧ FixedDivision Fm e CH := by
  obtain ⟨b,hb⟩ := CreditFinal.aggregate_iff_top_eventually hEx hHC Fm hp
  refine ⟨⟨max b (max x₄ x₃₉),?_⟩,CreditFinal.pair_of_top_volume hEx hHC Fm hp he ht x₄ hv,
    fixed_of_aligned Fm ht ha h⟩
  intro x hx i
  simp only [max_le_iff] at hx
  exact ⟨(hb x hx.1 i).mpr (hv x hx.2.1 i),h x hx.2.2 i⟩

#print axioms score_identity
#print axioms worst
#print axioms one_test
#print axioms fixed_of_aligned
#print axioms simultaneous
end Cyrilumi.Cotes.Representations
end

import CyrilumiPlafondLignes

/-!
CYRILUMI · Les deux minima dans la condition par mot
Cyril Szymanski avec ChatGPT et Codex. Données D7 de la formalisation
Alpöge et Claude, ab0b7522. Le test porte sur le réseau de lignes
et ses sous-réseaux. Il suppose un rang strictement positif.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Paliers
open Cyrilumi.QuotientHN

variable (D : D7)
local notation "φ" => realize D.div.RR.b D.div.RR.X
local notation "L₁" => D.div.RR.L
local notation "g₁" => slopeNormalisingConstant D.what₂.LL

def sourceValue (i : D.what₂.Word) : ℝ := (D.div.Nu i).mu - D.div.h i

def ByWord (limits : D.what₂.Word → ℝ) (r : ℝ) : Prop :=
  ∃ d : ℝ, (∃ i, sourceValue D i ≤ d+r) ∧
    ∀ j, D.div.RR.muDual + quotientCost D d 0 ≤ limits j

/-- La monotonie est prise pour le coût en moyenne sur le rang total. -/
theorem fee_mono (hRR : D.RRFull) {a b : ℝ} (h : a ≤ b) :
    quotientCost D a 0 ≤ quotientCost D b 0 := by
  have hA := (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 L₁ hRR.1).1
  rw [cost_eq D hRR, cost_eq D hRR]
  exact excess_anti φ L₁ hA g₁ (sub_le_sub_left h _)

variable (limits : D.what₂.Word → ℝ) (r : ℝ)

/-- Le mot qui minimise la pente diminuée de sa hauteur peut être
différent de celui qui impose le plafond le plus bas. -/
theorem word_minima :
    ∃ i j : D.what₂.Word, (∀ v, sourceValue D i ≤ sourceValue D v) ∧
      (∀ u, limits j ≤ limits u) := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image univ (sourceValue D) univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image univ limits univ_nonempty
  exact ⟨i,j,fun v => hi v (mem_univ _),fun u => hj u (mem_univ _)⟩

theorem two_minima (hRR : D.RRFull) {i j : D.what₂.Word}
    (hi : ∀ v, sourceValue D i ≤ sourceValue D v)
    (hj : ∀ u, limits j ≤ limits u) :
    ByWord D limits r ↔
    D.div.RR.muDual + quotientCost D (sourceValue D i-r) 0 ≤ limits j := by
  constructor
  · rintro ⟨d,⟨v,hv⟩,hd⟩
    have h : sourceValue D i-r ≤ d := by linarith only [hi v,hv]
    exact (add_le_add_right (fee_mono D hRR h) _).trans (hd j)
  · intro h
    exact ⟨sourceValue D i-r,⟨i,by linarith⟩,fun u => h.trans (hj u)⟩

/-- Le prix est défini même au rang zéro, avec la convention de Lean. -/
def StepCheck : Prop :=
  ∃ i j : D.what₂.Word, (∀ v, sourceValue D i ≤ sourceValue D v) ∧
    (∀ u, limits j ≤ limits u) ∧
    D.div.RR.muDual +
      2 * score φ (primalStep D (sourceValue D i-r) 0)
        ((r-sourceValue D i-g₁)/2) / rDim φ L₁ ≤ limits j

theorem step_check_iff (hRR : D.RRFull) : StepCheck D limits r ↔ ByWord D limits r := by
  have he (i : D.what₂.Word) : quotientCost D (sourceValue D i-r) 0 =
      2 * score φ (primalStep D (sourceValue D i-r) 0)
        ((r-sourceValue D i-g₁)/2) / rDim φ L₁ := by
    rw [quotientCost_primal D _ _ hRR]
    have ha : primalCut D (sourceValue D i-r) 0 = (r-sourceValue D i-g₁)/2 := by
      unfold primalCut
      ring
    rw [ha]
    rfl
  constructor
  · rintro ⟨i,j,hi,hj,h⟩
    exact (two_minima D limits r hRR hi hj).mpr (by rw [he i]; exact h)
  · intro h
    obtain ⟨i,j,hi,hj⟩ := word_minima D limits
    exact ⟨i,j,hi,hj,by rw [← he i]; exact (two_minima D limits r hRR hi hj).mp h⟩

/-- Un seul cran, à un seuil indépendant du mot qui donne le plafond. -/
theorem one_step (hRR : D.RRFull) (hr : 0 < rDim φ L₁) {i j : D.what₂.Word}
    (hi : ∀ v, sourceValue D i ≤ sourceValue D v)
    (hj : ∀ u, limits j ≤ limits u) :
    ByWord D limits r ↔
    2 * score φ (primalStep D (sourceValue D i-r) 0)
      ((r-sourceValue D i-g₁)/2) ≤ 2*deg φ L₁+(limits j+g₁)*rDim φ L₁ := by
  rw [two_minima D limits r hRR hi hj]
  have h := price_at_cut D hRR hr (sourceValue D i-r-limits j) 0 (limits j)
  rw [sub_add_cancel,degree_score,sub_add_cancel] at h
  rw [show (0-(sourceValue D i-r)-g₁)/2 = (r-sourceValue D i-g₁)/2 by ring] at h
  exact h

theorem all_steps (hRR : D.RRFull) (hr : 0 < rDim φ L₁) {i j : D.what₂.Word}
    (hi : ∀ v, sourceValue D i ≤ sourceValue D v)
    (hj : ∀ u, limits j ≤ limits u) :
    ByWord D limits r ↔
    ∀ P, IsSat φ L₁ P →
      2 * (deg φ P - deg φ L₁) + (sourceValue D i + g₁ - r) * rDim φ P ≤
        (limits j+g₁)*rDim φ L₁ := by
  have hA := (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 L₁ hRR.1).1
  rw [two_minima D limits r hRR hi hj]
  have h := price_all D hRR hr (sourceValue D i-r-limits j) 0 (limits j)
  rw [sub_add_cancel,degree_sat _ _ hA] at h
  rw [h]
  refine forall_congr' fun P => imp_congr_right fun _ => ?_
  unfold DegreeAt
  constructor <;> intro he <;> linarith only [he]

#print axioms fee_mono
#print axioms word_minima
#print axioms two_minima
#print axioms step_check_iff
#print axioms one_step
#print axioms all_steps
end Cyrilumi.Paliers
end

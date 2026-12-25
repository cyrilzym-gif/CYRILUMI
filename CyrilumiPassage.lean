import CyrilumiVariation
import CyrilumiQuotientHN

/-!
CYRILUMI · 25 décembre 2026 · Transport du coût du quotient
Cyril Szymanski avec ChatGPT et Codex. Les données D7 et l'opération
sur les réseaux sont celles du projet Alpöge–Claude, ab0b7522,
SetUnipotentTranslate.lean, lignes 25 à 31.
-/

open Finset Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.Lnk
open Formalism.LFunctionChainParameters.MatrixLatticeEstimates
open Module NumberField

noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN Cyrilumi.Variation

def replaceFrame (D : D7) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V)
    (h : D.what₂.Word → ℝ) : D7 :=
  let nu := fun u : D.what₂.Word => { D.div.Nu u with L := N u }
  let bound := sFrame nu h + D.div.RR.muMax
  { D with div := { D.div with h := h, Nu := nu, HH := max 1 bound, HH_ge := le_max_right _ _ } }

def Adapts (D E : D7) : Prop :=
  ∃ (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ),
    E = replaceFrame D N h

def frame (D : D7) : ℝ := sFrame D.div.Nu D.div.h

def profile (D : D7) :=
  let ρ := Formalism.HermitianLatticesTheory.realize D.div.RR.dualB D.div.RR.dualX
  fun j : Fin (rk ρ D.div.RR.dualL) =>
    2 * slopeList ρ D.div.RR.dualL j + slopeNormalisingConstant D.what₂.LL

def bill (D : D7) (W : ℝ) := quotientCost D (frame D) W

def adjustment (D E : D7) (W U : ℝ) :=
  share (profile D) (frame E - U) * ((frame E - U) - (frame D - W))

theorem cost_eq (D : D7) (κ W : ℝ) (hRR : D.RRFull) :
    quotientCost D κ W = cost (profile D) (κ-W) := by
  rw [← overD_eq_quotientCost D κ W hRR]
  unfold overD targetOver overflowMean cost profile
  simp only [add_zero,sub_zero]

theorem retained {D E : D7} (he : Adapts D E) (κ W : ℝ) :
    quotientCost E κ W = quotientCost D κ W := by
  obtain ⟨N,h,rfl⟩ := he
  rfl

theorem sandwich {D E : D7} (he : Adapts D E) (hr : D.RRFull) (W U : ℝ) :
    share (profile D) (frame D - W) * ((frame E - U) - (frame D - W)) ≤
      bill E U - bill D W ∧ bill E U - bill D W ≤ adjustment D E W U := by
  unfold bill adjustment
  rw [retained he, cost_eq D _ _ hr, cost_eq D _ _ hr]
  exact two_sided _ _ _

theorem exact_of_same {D E : D7} (he : Adapts D E) (hr : D.RRFull) (W U : ℝ)
    (hs : share (profile D) (frame D - W) = share (profile D) (frame E - U)) :
    bill E U - bill D W = adjustment D E W U := by
  obtain ⟨hl,hu⟩ := sandwich he hr W U
  rw [hs] at hl
  exact le_antisymm hu hl

/-- La proportion des pentes actives est un rapport de rangs réels. -/
theorem share_as_rank {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (s g : ℝ) :
    share (fun j => 2 * slopeList ρ L j + g) s =
      let Q := Formalism.F.quot (zl ρ L) (zl ρ (hnStep ρ L ((s-g)/2)))
      (Formalism.F.rk Q : ℝ) / (rk ρ L : ℝ) := by
  let a := (s-g)/2
  let T := hnStep ρ L a
  let Q := Formalism.F.quot (zl ρ L) (zl ρ T)
  obtain ⟨_, hc, _⟩ := polygon_slopes_characterization R V E ρ L hL
  have hs : IsSat ρ L T := (frameB_hnStep R V E ρ L hL a).1
  obtain ⟨_, hr, _⟩ := Formalism.F.degQuot E (zl ρ L) (zl ρ T) hL.2 hs.2
  have hq : rk ρ L = rk ρ T + Formalism.F.rk Q := hr
  have hp (j : Fin (rk ρ L)) : 2 * slopeList ρ L j + g < s ↔ ¬ (a ≤ slopeList ρ L j) := by
    unfold a
    rw [not_le]
    constructor <;> intro h <;> linarith
  have hc' : (univ.filter (fun j => a ≤ slopeList ρ L j)).card = rk ρ T := hc a
  have hi := card_filter_add_card_filter_not (s := (univ : Finset (Fin (rk ρ L))))
    (fun j => a ≤ slopeList ρ L j)
  rw [hc',card_univ,Fintype.card_fin] at hi
  have he : (univ.filter (fun j => ¬ a ≤ slopeList ρ L j)).card = Formalism.F.rk Q := by omega
  unfold share
  simp only [hp,he]
  <;> rfl

theorem family {ι : Type*} (I : Finset ι) (D E : ι → D7) (W U : ι → ℝ)
    (he : ∀ i ∈ I, Adapts (D i) (E i)) (hr : ∀ i ∈ I, (D i).RRFull)
    (B : ℝ) (hb : ∑ i ∈ I, (bill (D i) (W i) + adjustment (D i) (E i) (W i) (U i)) ≤ B) :
    ∑ i ∈ I, bill (E i) (U i) ≤ B := by
  refine le_trans (sum_le_sum fun i hi => ?_) hb
  linarith only [(sandwich (he i hi) (hr i hi) (W i) (U i)).2]

#print axioms cost_eq
#print axioms retained
#print axioms sandwich
#print axioms exact_of_same
#print axioms share_as_rank
#print axioms family
end Cyrilumi.Passage
end
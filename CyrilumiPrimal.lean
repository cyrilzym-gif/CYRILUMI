import CyrilumiQuotientHN

/-!
CYRILUMI · 25 décembre 2026 · Retour au réseau de lignes
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
On exprime le coût du quotient dual par un seul sous-réseau canonique
du réseau initial. Le critère arithmétique qui en résulte est conditionnel.
-/

open Finset Module NumberField
open Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)

noncomputable section
namespace Cyrilumi.QuotientHN

section General
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def score (ρ : V →+ E) (M : Submodule R V) (a : ℝ) : ℝ :=
  deg ρ M - a * (rk ρ M : ℝ)

/-- Le défaut du quotient est la différence des deux valeurs de la fonction affine. -/
theorem cut_value (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (a : ℝ) :
    (∑ j, max (a - slopeList ρ L j) 0) =
      score ρ (hnStep ρ L a) a - score ρ L a := by
  let T := hnStep ρ L a
  let Q := Formalism.F.quot (zl ρ L) (zl ρ T)
  have ht : IsSat ρ L T := (frameB_hnStep R V E ρ L hL a).1
  obtain ⟨_, hr, hd⟩ := Formalism.F.degQuot E (zl ρ L) (zl ρ T) hL.2 ht.2
  have hr' : (rk ρ L : ℝ) = (rk ρ T : ℝ) + (Formalism.F.rk Q : ℝ) := by
    exact_mod_cast (show rk ρ L = rk ρ T + Formalism.F.rk Q from hr)
  have hd' : deg ρ L = deg ρ T + Formalism.F.deg Q := hd
  rw [low_sum_eq_quotient ρ L hL a]
  unfold score
  rw [hr', hd']
  dsimp only [T,Q]
  ring

/-- La valeur maximale sur les sous-réseaux est atteinte à la coupure de Harder–Narasimhan.
La preuve compare les sommes sur le segment initial au défaut total. -/
theorem score_le_step (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L)
    (a : ℝ) (N : Submodule R V) (hN : N ≤ L) :
    score ρ N a ≤ score ρ (hnStep ρ L a) a := by
  obtain ⟨_, _, hsum, hpoly, _⟩ := polygon_slopes_characterization R V E ρ L hL
  have hr := ((saturation_basic_properties R V E ρ L hL).2.1 N L hN le_rfl).1
  have hj : score ρ N a ≤
      ∑ j : Fin (rk ρ L), if j.val < rk ρ N then slopeList ρ L j - a else 0 := by
    rw [← sum_ite_val_lt_sub_mul _ _ hr (slopeList ρ L) a]
    exact sub_le_sub (hpoly N hN) le_rfl
  have hid : score ρ L a = ∑ j, (slopeList ρ L j - a) := by
    rw [sum_sub_distrib, hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rfl
  apply (sub_le_sub_iff_right (score ρ L a)).mp
  rw [← cut_value ρ L hL a, hid]
  refine le_trans (sub_le_sub hj le_rfl) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · rw [sub_self]
    exact le_max_right _ _
  · rw [zero_sub, neg_sub]
    exact le_max_left _ _

theorem quotientExcess_step (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (a : ℝ) :
    quotientExcess ρ L a = 2 * (score ρ (hnStep ρ L a) a - score ρ L a) / (rk ρ L : ℝ) := by
  rw [← cut_value ρ L hL a, low_sum_eq_quotient ρ L hL a]
  rfl
end General

section Hermitian

variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Fintype ι] [DecidableEq ι]

theorem annihilator_score (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (A : Submodule (𝓞 K) V) (hA : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) (a : ℝ)
    (N : Submodule (𝓞 K) V) (hN : IsSat (realize b X) A N) :
    score (realize b.dualBasis (dualFrame X)) (dualLat A ⊓ DualPolygon.annO N) a -
      score (realize b.dualBasis (dualFrame X)) (dualLat A) a =
        score (realize b X) N (-a - slopeNormalisingConstant K) := by
  obtain ⟨hd, hr⟩ := DualPolygon.deg_R b X hX A hA hsp N hN
  obtain ⟨hda, hra⟩ := DualPolygon.deg_dual b X hX A hA hsp
  unfold score slopeNormalisingConstant logDisc
  rw [hd, hda, hr, hra]
  ring

/-- Dualité de la troncature. Le cran primal peut inclure des pentes exactement
égales au seuil. Leur contribution est nulle. -/
theorem dual_quotient_primal (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (hX : ∀ v, IsUnit (X v).det) (A : Submodule (𝓞 K) V) (hA : A.FG)
    (hsp : Submodule.span K (A : Set V) = ⊤) (a : ℝ) :
    quotientExcess (realize b.dualBasis (dualFrame X)) (dualLat A) a =
      2 * score (realize b X) (hnStep (realize b X) A (-a - slopeNormalisingConstant K))
        (-a - slopeNormalisingConstant K) / (rk (realize b X) A : ℝ) := by
  let ρ := realize b X
  let σ := realize b.dualBasis (dualFrame X)
  let t := -a - slopeNormalisingConstant K
  let P := hnStep ρ A t
  let T := hnStep σ (dualLat A) a
  haveI : FiniteDimensional K V := Module.Finite.of_basis b
  have hL : IsLat ρ A := (place_lattice_structure _ _ _ b X hX A hA).1
  have hD : IsLat σ (dualLat A) :=
    (place_lattice_structure _ _ _ b.dualBasis (dualFrame X) (DualPolygon.dualFrame_unit X hX)
      (dualLat A) (DualPolygon.dualLat_fg A hsp)).1
  have hp : IsSat ρ A P := (frameB_hnStep _ _ _ ρ A hL t).1
  have ht : IsSat σ (dualLat A) T := (frameB_hnStep _ _ _ σ (dualLat A) hD a).1
  have heq : score σ T a - score σ (dualLat A) a = score ρ P t := by
    apply le_antisymm
    · obtain ⟨N, hn, hr, hd⟩ := DualPolygon.corr_R b X hX A hA hsp T ht.1
      have hsc : score σ T a ≤ score σ (dualLat A ⊓ DualPolygon.annO N) a := by
        unfold score
        rw [hr]
        exact sub_le_sub hd le_rfl
      refine le_trans (sub_le_sub hsc le_rfl) ?_
      rw [annihilator_score b X hX A hA hsp a N hn]
      exact score_le_step ρ A hL t N hn.1
    · have hsc : score σ (dualLat A ⊓ DualPolygon.annO P) a ≤ score σ T a :=
        score_le_step σ (dualLat A) hD a _ inf_le_left
      rw [← annihilator_score b X hX A hA hsp a P hp]
      exact sub_le_sub hsc le_rfl
  rw [quotientExcess_step _ _ hD a, heq, (DualPolygon.deg_dual b X hX A hA hsp).2]

end Hermitian

/-- Le seuil noté W−κ en pentes normalisées. -/
def primalCut (D : D7) (κ W : ℝ) : ℝ :=
  (W - κ - slopeNormalisingConstant D.what₂.LL) / 2

def primalStep (D : D7) (κ W : ℝ) : Submodule (𝓞 D.what₂.LL) D.div.RR.V :=
  hnStep (realize D.div.RR.b D.div.RR.X) D.div.RR.L (primalCut D κ W)

theorem primalStep_saturated (D : D7) (κ W : ℝ) (hRR : D.RRFull) :
    IsSat (realize D.div.RR.b D.div.RR.X) D.div.RR.L (primalStep D κ W) :=
  (frameB_hnStep _ _ _ _ D.div.RR.L
    (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 D.div.RR.L hRR.1).1
      (primalCut D κ W)).1

theorem quotientCost_primal (D : D7) (κ W : ℝ) (hRR : D.RRFull) :
    quotientCost D κ W =
      2 * score (realize D.div.RR.b D.div.RR.X) (primalStep D κ W) (primalCut D κ W) /
        (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ) := by
  have he : -((κ - W - slopeNormalisingConstant D.what₂.LL) / 2) -
      slopeNormalisingConstant D.what₂.LL = primalCut D κ W := by
    unfold primalCut
    ring
  have hm := dual_quotient_primal D.div.RR.b D.div.RR.X D.div_good.1 D.div.RR.L
      hRR.1 hRR.2 ((κ - W - slopeNormalisingConstant D.what₂.LL) / 2)
  rw [he] at hm
  exact hm

/-- Une seule inégalité de degré, avec un budget proportionnel au rang total.
Le cas de rang nul est inclus avec la convention de division de Lean. -/
theorem quotientCost_le_of_primal (D : D7) (κ W B : ℝ) (hRR : D.RRFull) (hB : 0 ≤ B)
    (hdeg : let ρ := realize D.div.RR.b D.div.RR.X
            let P := primalStep D κ W
            2 * deg ρ P + (slopeNormalisingConstant D.what₂.LL + κ - W) * (rk ρ P : ℝ)
              ≤ B * (rk ρ D.div.RR.L : ℝ)) :
    quotientCost D κ W ≤ B := by
  rw [quotientCost_primal D κ W hRR]
  rcases Nat.eq_zero_or_pos (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L) with h | h
  · rw [h, Nat.cast_zero, div_zero]
    exact hB
  apply (div_le_iff₀ (by exact_mod_cast h :
    (0:ℝ) < rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L)).2
  unfold score primalCut
  dsimp only at hdeg
  linarith only [hdeg]

#print axioms score_le_step
#print axioms dual_quotient_primal
#print axioms quotientCost_primal
#print axioms quotientCost_le_of_primal

end Cyrilumi.QuotientHN
end

import CyrilumiFenetre

/-!
CYRILUMI · 25 décembre 2026 · Seuil de la cinquième composante
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Le déplacement est effectué à l'arrivée, après transport.
Les cartes, leurs coûts et la borne de base restent des entrées explicites.
-/

open Finset Formalism.HN Module NumberField Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.QuotientHN

theorem positive_anti {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (hl : IsLat ρ L) (g : ℝ) {a b : ℝ} (h : a ≤ b) :
    positiveTotal ρ L b g ≤ positiveTotal ρ L a g := by
  unfold positiveTotal
  rw [← excess_step_eq _ _ hl, ← excess_step_eq _ _ hl]
  exact sum_le_sum fun _ _ => max_le_max (sub_le_sub_left h _) le_rfl

theorem quotient_shift (D : D7) (κ T W : ℝ) (hRR : D.RRFull) {u : ℝ}
    (hu : 0 ≤ u) (hw : T-u ≤ W) :
    quotientCost D κ W ≤ quotientCost D κ T + u := by
  let ρ := realize D.div.RR.b D.div.RR.X
  let A := D.div.RR.L
  let g := slopeNormalisingConstant D.what₂.LL
  have hl : IsLat ρ A :=
    (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X D.div_good.1 D.div.RR.L hRR.1).1
  have h := (positive_anti ρ A hl g
    (show T-κ-u ≤ W-κ by linarith)).trans (shift_positive ρ A hl (T-κ) g u hu)
  rw [quotientCost_primal D κ W hRR, quotientCost_primal D κ T hRR]
  change positiveTotal ρ A (W-κ) g / (rk ρ A : ℝ) ≤
    positiveTotal ρ A (T-κ) g / (rk ρ A : ℝ) + u
  rcases Nat.eq_zero_or_pos (rk ρ A) with hr | hr
  · simpa only [hr, Nat.cast_zero, div_zero, zero_add] using hu
  have hp : (0:ℝ) < rk ρ A := by exact_mod_cast hr
  apply (div_le_iff₀ hp).2
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact h

theorem window_of_cost (D : D7) (κ T W b u : ℝ) (hRR : D.RRFull)
    (hc : quotientCost D κ T ≤ u) (hu : u ≤ 6*b) (hw : T-6*b+u ≤ W) :
    quotientCost D κ W ≤ 6*b := by
  have h := quotient_shift D κ T W hRR (sub_nonneg.mpr hu) (by linarith)
  linarith only [h,hc]

variable (D : D7) (κ H W β h α : ℝ) (hRR : D.RRFull)
    {V ι I : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (B : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hB : B.FG)
    (f : I → D.div.RR.V →ₗ[D.what₂.LL] V)
    (hmap : ∀ i, D.div.RR.L.map ((f i).restrictScalars (𝓞 D.what₂.LL)) ≤ B)
    (hht : ∀ i, htMap D.div.RR.b D.div.RR.X b X (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span D.what₂.LL (D.div.RR.L : Set D.div.RR.V),
        (∀ i, f i x = 0) → x = 0)

include hRR hX hB hmap hht hinj in
theorem window_maps
    (ha : 0 ≤ α) (ha' : α ≤ 5*β)
    (hb : positiveTotal (realize b X) B (H-κ) (slopeNormalisingConstant D.what₂.LL) ≤
       α * (rk (realize b X) B : ℝ))
    (hr : 5 * (Fintype.card I : ℝ) * (rk (realize b X) B : ℝ) ≤
       6 * (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ))
    (hw : H+h-6*β+6*α/5 ≤ W) :
    quotientCost D κ W ≤ 6*β := by
  apply window_of_cost D κ (H+h) W β (6*α/5) hRR _ (by linarith) hw
  have hm := cost_from_maps D κ (H+h) hRR b X B hX hB f h hmap hht hinj
  rw [show H+h-κ-h = H-κ by ring] at hm
  apply hm.trans
  rcases Nat.eq_zero_or_pos (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L) with hs | hs
  · rw [hs, Nat.cast_zero, div_zero]
    positivity
  apply (div_le_iff₀ (by exact_mod_cast hs :
    (0:ℝ) < rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L)).2
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hr ha]

include hRR hX hB hmap hht hinj in
/-- Si le coût à la base est nul, aucune contrainte sur le nombre de cartes. -/
theorem window_zero
    (hb : 0 ≤ β)
    (hz : positiveTotal (realize b X) B (H-κ) (slopeNormalisingConstant D.what₂.LL) = 0)
    (hw : H+h-6*β ≤ W) :
    quotientCost D κ W ≤ 6*β := by
  have hm := cost_from_maps D κ (H+h) hRR b X B hX hB f h hmap hht hinj
  rw [show H+h-κ-h = H-κ by ring,hz,mul_zero,zero_div] at hm
  exact window_of_cost D κ (H+h) W β 0 hRR hm (by positivity) (by simpa using hw)

#print axioms positive_anti
#print axioms quotient_shift
#print axioms window_of_cost
#print axioms window_maps
#print axioms window_zero
end Cyrilumi.QuotientHN
end
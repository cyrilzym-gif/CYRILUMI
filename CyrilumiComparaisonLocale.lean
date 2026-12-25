import CyrilumiCotes

/-!
CYRILUMI · Comparaison du calcul signé et du calcul majoré
Cyril Szymanski avec ChatGPT et Codex. L'étape signée est celle
d'IndefRows.stepB. La comparaison emploie divisor_bounds_sum sur les
seules places tordues. Les deux résultats proviennent de la formalisation
Alpöge et Claude, ab0b7522. Les bases locales sont identiques des deux côtés.
-/
open Module NumberField IsDedekindDomain Formalism.HN
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.Cotes.BasePlaces
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs} {P : IndefSide Df N}
    (b : BasePlaces P)

def direct : ℝ :=
  kMean P.κ + ((∑ j, lcv (P.XW j) (P.M j)) +
    ∑ y ∈ P.Tw, lw y * ∑ j, P.Aw j y) / (P.D : ℝ) + b.gramSum

def twistCharge (R : IndefSide Df N) : ℝ :=
  ∑ y ∈ R.Tw, lw y * (2 / ellw y ^ 2)

set_option maxHeartbeats 8000000 in
theorem dual_direct (wf : Df.WF) : P.muCC ≤ b.direct := by
  obtain ⟨_,h⟩ := P.toIndefRows.stepB weak_form_b spectral_determinant_formula
    gram_determinant_quotient_metric lemmaRb lattice_gluing wf b.eb b.basis
  have hp := P.toIndefRows.D_pos
  have hd : 0 < (P.D : ℝ) := by exact_mod_cast hp
  have hm : P.muCC = lcv P.XE P.RR / (P.D : ℝ) :=
    dual_lattice_measure K P.D hp P.XE P.frames.1 P.RR
      (P.toIndefRows.RR_spec lattice_gluing wf).1
  have hz (y) (hy : y ∉ P.Tw) : ∑ j, P.Aw j y = 0 :=
    Finset.sum_eq_zero fun j _ => (b.untwisted y hy j).1
  have hs : Function.support (fun y => lw y *
      ((vw y (Df.Gm b.eb (P.μ y) y) : ℝ) + ∑ j, P.Aw j y)) ⊆ (b.Sy : Set _) := by
    intro y hy
    by_contra hc
    apply hy
    simp [b.outside y hc,hz y (fun ht => hc (b.cover ht))]
  rw [finsum_eq_sum_of_support_subset _ hs] at h
  have ht : (∑ y ∈ P.Tw, lw y * ∑ j, P.Aw j y) =
      ∑ y ∈ b.Sy, lw y * ∑ j, P.Aw j y := by
    apply Finset.sum_subset b.cover
    intro y _ hy
    rw [hz y hy,mul_zero]
  have hg : b.gramSum * (P.D : ℝ) =
      ∑ y ∈ b.Sy, lw y * (vw y (Df.Gm b.eb (P.μ y) y) : ℝ) := by
    unfold gramSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [gramValue, mul_assoc, div_mul_cancel₀ _ hd.ne']
  simp_rw [mul_add (Formalism.DivisionValues.lw (K := K) _) _ _] at h
  rw [Finset.sum_add_distrib, ← ht] at h
  change lcv P.XE P.RR ≤ (P.D : ℝ) * kMean P.κ + (∑ j, lcv (P.XW j) (P.M j)) +
    ((∑ y ∈ b.Sy, lw y * (vw y (Df.Gm b.eb (P.μ y) y) : ℝ)) +
     ∑ y ∈ P.Tw, lw y * ∑ j, P.Aw j y) at h
  rw [hm, direct, div_le_iff₀ hd, add_mul, add_mul, hg, div_mul_cancel₀ _ hd.ne']
  linarith only [h]

set_option maxHeartbeats 12000000 in
theorem compare_direct :
    b.direct + (b.ramSum - twistCharge P) ≤ b.ceiling := by
  have hI : ∀ y ∈ P.Tw, ∑ j, ((P.Iw j (P.μ y) y : ℝ) + (P.Iw j (P.μ y) (conjPl y) : ℝ)) ≤
      (∑ j, (2 * ((ramw y : ℝ) * N.F0 y j) + (ramw y : ℝ) * P.err0 y j) +
      2 / ellw y ^ 2) * (P.D : ℝ) := by
    intro y hy
    rw [(ramified_basic_bound K y).2.2.2.2]
    exact P.on.1 y hy
  have hj : ∀ y ∈ P.Tw, ∀ j, (jw (Df.HT j (P.μ y)) y (Df.Tl j (P.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * N.J0 (P.μ y) y j) * (P.D : ℝ) + residual P y j := by
    intro y _ j
    unfold residual
    exact le_of_eq (by ring)
  have hc := divisor_bounds_sum (HeightOneSpectrum (𝓞 K)) Bs.J P.Tw P.D
    P.toIndefRows.D_pos ((∑ j, lcv (P.XW j) (P.M j)) +
      ∑ y ∈ P.Tw, lw y * ∑ j, P.Aw j y)
    0 0 (twistCharge P) (fun j => lcv (P.XW j) (P.M j)) N.l3 N.E1 (errorAt P)
    lw ellw (fun _ => 0) (fun _ => 0)
    (fun y j => (P.Iw j (P.μ y) y : ℝ)) (fun y j => (P.Iw j (P.μ y) (conjPl y) : ℝ))
    (fun y j => (jw (Df.HT j (P.μ y)) y (Df.Tl j (P.μ y)) : ℝ))
    (fun y j => (ramw y : ℝ) * N.F0 y j) (fun y j => (ramw y : ℝ) * P.err0 y j)
    (fun y j => (ramw y : ℝ) * N.J0 (P.μ y) y j) (residual P)
    lw_nonneg' (by simp [IndefData.Aw]) (by simp) (by simp) P.l3 hI hj P.on.2.2
    (fun _ => le_rfl) le_rfl
  unfold direct ceiling
  linarith only [hc]

theorem direct_le : b.direct ≤ b.ceiling := by
  have h : twistCharge P ≤ b.ramSum := by
    apply Finset.sum_le_sum_of_subset_of_nonneg b.cover
    intro y _ _
    exact mul_nonneg (lw_nonneg' y) (div_nonneg (by norm_num) (sq_nonneg _))
  linarith only [b.compare_direct,h]

#print axioms dual_direct
#print axioms compare_direct
#print axioms direct_le
end Cyrilumi.Cotes.BasePlaces
end

import CyrilumiCotes

/-!
CYRILUMI · Bases locales et support fini du déterminant de Gram
Cyril Szymanski avec ChatGPT et Codex. Les constructions et théorèmes de
référence sont ceux d'Alpöge et Claude, ab0b7522. Le test de positivité
du poids suit leur argument dans SecondComplementParameterBounds.
-/
open Module NumberField IsDedekindDomain
open Formalism.L2.Indef Formalism.DivisionValues
noncomputable section
namespace Cyrilumi.Cotes
variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs} (P : IndefSide Df N)

omit [StarRing K] [IsTotallyComplex K] in
theorem weight_pos (y : HeightOneSpectrum (𝓞 K)) : 0 < lw y := by
  have hn : Ideal.absNorm y.asIdeal ≠ 0 := by rw [Ne,Ideal.absNorm_eq_zero_iff]; exact y.ne_bot
  have hu : Ideal.absNorm y.asIdeal ≠ 1 := by rw [Ne,Ideal.absNorm_eq_one_iff]; exact y.isPrime.ne_top
  unfold lw
  refine div_pos (Real.log_pos ?_) (by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K))
  exact_mod_cast (show 1 < Ideal.absNorm y.asIdeal by omega)

set_option maxHeartbeats 8000000 in
theorem places_exist (wf : Df.WF) (hu : P.toIndefData.Untwisted N) :
    Nonempty (BasePlaces P) := by
  classical
  choose eb heb using fun (t : Bs.Tup) (y : HeightOneSpectrum (𝓞 K)) =>
    semilocal_basis_exists K _ _ (wf.Lam_lat t) y
  have hf := StepBAux.G_finite valuation_basic_properties index_change_formula
    covolume_via_basis prod_formula' Bs.v0 wf.conj (Df.dQ Bs.μ0)
    (Df.XQ Bs.μ0) (fun v => (wf.XQ_quot Bs.μ0 v).1) (Df.abelian₂ Bs.μ0) (wf.Lam_lat _)
    (Df.Gm eb Bs.μ0) (eb Bs.μ0) (heb Bs.μ0) (fun y =>
      (gram_determinant_quotient_metric K Bs.K0 wf.cm Bs.v0 wf.conj
        (Df.nV Bs.μ0) (Df.dQ Bs.μ0) (Df.HV Bs.μ0) (wf.HV_rat _) (wf.HV_pos _)
        (Df.Pq Bs.μ0) (wf.Pq_surj _) (Df.XQ Bs.μ0) (wf.XQ_quot _) (eb Bs.μ0 y)).2)
  refine ⟨⟨hu, eb, heb, P.Tw ∪ hf.toFinset, Finset.subset_union_left, ?_⟩⟩
  intro y hy
  have hm : P.μ y = Bs.μ0 := by
    by_contra hn
    exact hy (Finset.mem_union.mpr (Or.inl ((P.h0.2 y).mpr hn)))
  rw [hm]
  by_contra hn
  apply hy
  refine Finset.mem_union.mpr (Or.inr (hf.mem_toFinset.mpr ?_))
  exact mul_ne_zero (weight_pos y).ne' (Int.cast_ne_zero.mpr hn)

namespace BasePlaces
variable {P} (b : BasePlaces P)

/-- Le support minimal pour les bases de b. Les places tordues restent imposées. -/
def trim : BasePlaces P := by
  classical
  let S := b.Sy.filter (fun y => y ∈ P.Tw ∨ vw y (Df.Gm b.eb (P.μ y) y) ≠ 0)
  refine ⟨b.untwisted,b.eb,b.basis,S,fun y hy => Finset.mem_filter.mpr
    ⟨b.cover hy,Or.inl hy⟩,?_⟩
  intro y hy
  by_cases hm : y ∈ b.Sy
  · by_contra hn
    exact hy (Finset.mem_filter.mpr ⟨hm, Or.inr hn⟩)
  · exact b.outside y hm

theorem trim_mem (y : HeightOneSpectrum (𝓞 K)) :
    y ∈ b.trim.Sy ↔ y ∈ P.Tw ∨ vw y (Df.Gm b.eb (P.μ y) y) ≠ 0 := by
  classical
  change y ∈ b.Sy.filter (fun z => z ∈ P.Tw ∨ vw z (Df.Gm b.eb (P.μ z) z) ≠ 0) ↔ _
  rw [Finset.mem_filter]
  exact and_iff_right_of_imp (fun h => h.elim (fun h => b.cover h) (fun hn => by
    by_contra hm
    exact hn (b.outside y hm)))

theorem trim_subset : b.trim.Sy ⊆ b.Sy := fun y hy =>
  ((b.trim_mem y).mp hy).elim (fun h => b.cover h) (fun hn => by
    by_contra hm
    exact hn (b.outside y hm))

theorem trim_improves : b.trim.ceiling ≤ b.ceiling := by
  have eg : b.trim.gramSum = b.gramSum := by
    unfold gramSum
    change (∑ y ∈ b.trim.Sy, lw y * b.gramValue y) = _
    apply Finset.sum_subset b.trim_subset
    intro y _ h
    have hz : vw y (Df.Gm b.eb (P.μ y) y) = 0 := b.trim.outside y h
    simp [gramValue,hz]
  have er : b.trim.ramSum ≤ b.ramSum := by
    unfold ramSum
    apply Finset.sum_le_sum_of_subset_of_nonneg b.trim_subset
    intro y _ _
    exact mul_nonneg (weight_pos y).le (div_nonneg (by norm_num) (sq_nonneg _))
  unfold ceiling
  rw [eg]
  exact add_le_add le_rfl er

end BasePlaces
#print axioms weight_pos
#print axioms places_exist
#print axioms BasePlaces.trim_mem
#print axioms BasePlaces.trim_subset
#print axioms BasePlaces.trim_improves
end Cyrilumi.Cotes
end

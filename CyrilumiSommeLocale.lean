import TrancheBase7
import CyrilumiNormalisations

/-!
CYRILUMI · Borne du dual par la somme locale signée
Cyril Szymanski avec ChatGPT et Codex. L'étape décisive ici est
IndefRows.stepB de la formalisation Alpöge et Claude, ab0b7522.
La somme de la source est conservée avant toute majoration terme à terme.
-/
open Module NumberField IsDedekindDomain Formalism.HN
open Formalism.L2.Indef Formalism.DivisionValues
open Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.SommeLocale

variable {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    {Bs : DefBase K} {Df : DefSide Bs} (R : IndefRows Df)

/-- Le choix des bases est fixé une fois pour toutes, indépendamment du mot. -/
def basisAt (wf : Df.WF) (t : Bs.Tup) (y : HeightOneSpectrum (𝓞 K)) :
    Fin (Df.dQ t) → Fin (Df.dQ t) → K :=
  Classical.choose (semilocal_basis_exists K _ _ (wf.Lam_lat t) y)

theorem isBasisAt (wf : Df.WF) (t : Bs.Tup) (y : HeightOneSpectrum (𝓞 K)) :
    IsLocBasis (Df.abelian₂ t) y (basisAt wf t y) :=
  Classical.choose_spec (semilocal_basis_exists K _ _ (wf.Lam_lat t) y)

def term (wf : Df.WF) (y : HeightOneSpectrum (𝓞 K)) : ℝ :=
  lw y * ((vw y (Df.Gm (basisAt wf) (R.μ y) y) : ℝ) + ∑ j, R.Aw j y)

def framesTotal : ℝ := ∑ j, lcv (R.XW j) (R.M j)

def budget (wf : Df.WF) : ℝ :=
  kMean R.κ + (framesTotal R + ∑ᶠ y, term R wf y) / (R.D : ℝ)

set_option maxHeartbeats 8000000 in
theorem finite_and_dual (wf : Df.WF) :
    (Function.support (term R wf)).Finite ∧ R.muCC ≤ budget R wf := by
  obtain ⟨hf,h⟩ := R.stepB weak_form_b spectral_determinant_formula
    gram_determinant_quotient_metric lemmaRb lattice_gluing wf (basisAt wf) (isBasisAt wf)
  refine ⟨hf, ?_⟩
  have hr := (R.RR_spec lattice_gluing wf).1
  have hp := R.D_pos
  have hd : 0 < (R.D : ℝ) := by exact_mod_cast hp
  have hm : R.muCC = lcv R.XE R.RR / (R.D : ℝ) :=
    dual_lattice_measure K R.D hp R.XE R.frames.1 R.RR hr
  change lcv R.XE R.RR ≤ (R.D : ℝ) * kMean R.κ + framesTotal R + ∑ᶠ y, term R wf y at h
  rw [hm, budget, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith only [h]

theorem finite_test (wf : Df.WF) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : Function.support (term R wf) ⊆ (S : Set _)) (B : ℝ) :
    budget R wf ≤ B ↔
      framesTotal R + ∑ y ∈ S, term R wf y ≤ (B - kMean R.κ) * (R.D : ℝ) := by
  have hd : 0 < (R.D : ℝ) := by exact_mod_cast R.D_pos
  unfold budget
  rw [finsum_eq_sum_of_support_subset _ hs, ← le_sub_iff_add_le', div_le_iff₀ hd]

theorem dual_of_total (wf : Df.WF) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hs : Function.support (term R wf) ⊆ (S : Set _)) (B : ℝ)
    (ht : framesTotal R + ∑ y ∈ S, term R wf y ≤ (B - kMean R.κ) * (R.D : ℝ)) :
    R.muCC ≤ B :=
  (finite_and_dual R wf).2.trans ((finite_test R wf S hs B).mpr ht)

#print axioms isBasisAt
#print axioms finite_and_dual
#print axioms finite_test
#print axioms dual_of_total
end Cyrilumi.SommeLocale
end

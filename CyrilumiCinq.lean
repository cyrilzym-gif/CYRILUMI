import TrancheBase7
import CyrilumiNormalisations

/-!
CYRILUMI · Spécialisation aux cinq théorèmes géométriques de référence
Cyril Szymanski avec ChatGPT et Codex. Les preuves de ces cinq résultats
proviennent de la formalisation Alpöge et Claude, ab0b7522. L'inégalité
générale BoundsMu est fournie par slope_bounds. Les données locales restent requises.
-/
open Module NumberField IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.HermitianLatticesTheory (realize)
open Cyrilumi.QuotientHN Cyrilumi.Blocs Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.AmontBase

set_option maxHeartbeats 8000000 in
theorem side_five {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    (wf : Df.WF) (S : IndefSide Df N) (hU : S.toIndefData.Untwisted N)
    (eb : ∀ t, HeightOneSpectrum (𝓞 D.what₂.LL) → Fin (Df.dQ t) → Fin (Df.dQ t) → D.what₂.LL)
    (heb : ∀ t w, IsLocBasis (Df.abelian₂ t) w (eb t w))
    (Sy : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) (hSy : S.Tw ⊆ Sy)
    (hG0 : ∀ y, y ∉ Sy → vw y (Df.Gm eb (S.μ y) y) = 0)
    (LG E3 : ℝ) (E2 : Bs.J → ℝ)
    (gy : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ)
    (ηy : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.J → ℝ)
    (hi : ∀ y ∈ Sy, (vw y (Df.Gm eb (S.μ y) y) : ℝ) ≤ (S.D : ℝ) * gy y)
    (hLG : ∑ y ∈ Sy, lw y * gy y ≤ LG)
    (hiv : ∀ y ∈ S.Tw, ∀ j, (jw (Df.HT j (S.μ y)) y (Df.Tl j (S.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * N.J0 (S.μ y) y j) * (S.D : ℝ) + ηy y j)
    (hE2 : ∀ j, ∑ y ∈ S.Tw, lw y * ηy y j / (S.D : ℝ) ≤ E2 j)
    (hE3 : ∑ y ∈ Sy, lw y * (2 / ellw y ^ 2) ≤ E3)
    (e : Bs.J ≃ Fin D.R.m) {w El3 err : ℝ}
    (tie : ∀ y j, N.F0 y j = L.F ((e j).val + 1) (D.plEq.symm y))
    (main : (∑ j, N.l3 j) ≤ w + El3)
    (errors : El3 + LG + (∑ j, (N.E1 j + E2 j)) + E3 ≤ err)
    {T Λ Q c m lam h rhs r : ℝ}
    (qb : (∑ j, N.l3 j) + 2 * (∑ j, ∑ y ∈ S.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) +
      LG + (∑ j, (N.E1 j + E2 j)) + E3 + T + 28*Λ ≤ Q)
    (rule : DivisionRule w err (1+c*(m*lam)) h rhs)
    (hc : 28 ≤ c) (hm : 1 ≤ m) (hl : 0 ≤ lam) (hΛ : Λ ≤ lam)
    (hr : rhs ≤ r) :
    (T - kMean S.κ) + S.muCC + 28*Λ ≤ Q ∧
    S.muCC + 1 + 28*Λ ≤ r - (h - kMean S.κ) + L.Fo := by
  have hb := S.boundsMu Formalism.DivisorInequality.slope_bounds
    spectral_determinant_formula gram_determinant_quotient_metric lattice_gluing
    ramified_basic_bound wf hU eb heb Sy hSy hG0 LG E3 E2 gy ηy hi hLG hiv hE2 hE3
  change S.muCC ≤ kMean S.κ + (∑ j, N.l3 j) +
    2 * (∑ j, ∑ y ∈ S.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) +
    LG + (∑ j, (N.E1 j + E2 j)) + E3 at hb
  refine ⟨by linarith only [hb,qb],?_⟩
  have ha := Cyrilumi.Places.base_from_places L e S.Tw N.F0 tie
    (fun y hy j => (hU y hy j).2) N.l3 N.E1 E2
    (μ := S.muCC) (κ := kMean S.κ) hb main errors
  exact limit_of_record rule ha hc hm hl hΛ hr

#print axioms side_five
end Cyrilumi.AmontBase
end

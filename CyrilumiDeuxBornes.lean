import AmontBase
import CyrilumiNormalisations

/-!
CYRILUMI · Le même réseau pour la réserve et la division
Cyril Szymanski avec ChatGPT et Codex. Les champs utilisés proviennent
de IndefSide et de DivInputs0R de la formalisation Alpöge et Claude,
ab0b7522. Les données numériques, la règle de division, les hypothèses
géométriques et les estimations locales restent des prémisses.
-/

open Module NumberField IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.HermitianLatticesTheory (realize)
open Cyrilumi.QuotientHN Cyrilumi.Blocs Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.AmontBase

set_option maxHeartbeats 8000000 in
theorem side_bounds {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D)
    (hM : Formalism.DivisorInequality.BoundsMu) (hS : SpecDet)
    (hR0 : GramDeterminantQuotientMetric) (hG : LatticeGlue) (hRam : RamBasic)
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
  constructor
  · have hb := S.boundsMu hM hS hR0 hG hRam wf hU eb heb Sy hSy hG0 LG E3 E2 gy ηy
      hi hLG hiv hE2 hE3
    change S.muCC ≤ kMean S.κ + (∑ j, N.l3 j) +
      2 * (∑ j, ∑ y ∈ S.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) +
      LG + (∑ j, (N.E1 j + E2 j)) + E3 at hb
    linarith only [hb,qb]
  · have hb := base_of_side L hM hS hR0 hG hRam wf S hU eb heb Sy hSy hG0 LG E3
      E2 gy ηy hi hLG hiv hE2 hE3 e tie main errors
    exact limit_of_record rule hb hc hm hl hΛ hr

#print axioms side_bounds
end Cyrilumi.AmontBase
end

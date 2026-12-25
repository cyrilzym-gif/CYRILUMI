import GeoBase
import AmontGlue
import CyrilumiDeuxBornes

/-!
CYRILUMI · Spécialisation aux quatre théorèmes géométriques de référence
Cyril Szymanski avec ChatGPT et Codex. Les preuves de ces quatre résultats
proviennent de la formalisation Alpöge et Claude, ab0b7522. L'inégalité
générale BoundsMu reste ici une prémisse explicite.
-/
open Module NumberField IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.HermitianLatticesTheory (realize)
open Cyrilumi.QuotientHN Cyrilumi.Blocs Cyrilumi.Paliers
noncomputable section
namespace Cyrilumi.AmontBase

set_option maxHeartbeats 8000000 in
theorem side_four {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D)
    (hM : Formalism.DivisorInequality.BoundsMu)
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
  obtain ⟨hS,hR,hRam⟩ := Cyrilumi.GeoBase.geometric_inputs
  exact side_bounds L hM hS hR lattice_gluing hRam wf S hU eb heb Sy hSy hG0
    LG E3 E2 gy ηy hi hLG hiv hE2 hE3 e tie main errors qb rule hc hm hl hΛ hr

#print axioms side_four
end Cyrilumi.AmontBase
end

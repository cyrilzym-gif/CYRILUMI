import Formalism.SizeWindowBrackets.SChain

/-!
CYRILUMI · 25 décembre 2026 · Une borne pour chaque translaté
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
La définition de l'écart et les deux changements d'indice utilisent les
conventions d'Alpöge et Claude, SChain et ChTop. Le contrôle arithmétique
avant majoration du reste est une entrée de ce module.
-/

open Formalism Formalism.D5 Formalism.RankGapBounds.WeightedMeanData
open Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
open Formalism.LFunctionChainParameters.WeightedSlopeBounds
open Formalism.LFunctionChainParameters.characterSumData
open Formalism.LFunctionChainParameters.ThickSetMeanBounds
noncomputable section
namespace Cyrilumi.Translates

theorem each_of_pos_mean {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (a : ℝ) (ha : umean z ≤ a) (t : ι) :
    z t ≤ Fintype.card ι * a := by
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (div_le_iff₀ hc).mp (show (∑ i, z i) / (Fintype.card ι : ℝ) ≤ a from ha)
  rw [mul_comm] at h
  exact (Finset.single_le_sum (f := z) (fun i _ => hz i) (Finset.mem_univ t)).trans h

theorem spare_mB {m b n v B : ℝ} (hm : 2 ≤ m) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (hv : 1 ≤ v) (he : B = 2*n*m*b*v) : n*(6*b) ≤ m*B := by
  have hm' : 6 ≤ 2*m^2 := by nlinarith
  have hp := mul_le_mul_of_nonneg_right
    (hm'.trans (le_mul_of_one_le_right (by positivity) hv)) (mul_nonneg hn hb)
  rw [he]
  linarith only [hp]

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {W : H → Type} [∀ u, Fintype (W u)] [∀ u, Nonempty (W u)]
    {Top : Type} [Fintype Top] {m f : ℕ}

theorem pointwise (P : Data H W Top m f) (z : H → ℝ) (J R : ℝ)
    (hz : ∀ t, 0 ≤ z t) (ha : umean z ≤ 6*P.b) (hb : 0 ≤ P.b)
    (hm : 2 ≤ m) (hv : 1 ≤ P.x ^ P.ε)
    (hB : P.B0 = 2 * Fintype.card H * (m:ℝ) * P.b * P.x ^ P.ε)
    (hgap : ∀ t, P.ASK t - P.Main t ≤ J - 6*P.b + z t)
    (hwin : J + (m:ℝ)*P.B0 ≤ R) :
    ∀ t, P.ASK t - P.Main t ≤ R := by
  intro t
  have hp := spare_mB (by exact_mod_cast hm : (2:ℝ) ≤ m) hb
    (Nat.cast_nonneg (Fintype.card H)) hv hB
  linarith only [hp, hb, hgap t, hwin, each_of_pos_mean z hz _ ha t]

def gap (D : ArithData H) (N : ℕ) (ell : AddChar (E0 × H) ℂ → ℂ)
    (TT : Finset H) (a : H → ℝ) (w : H → Fin m → E0 × H → ℝ) (u : H) : ℝ :=
  ∑ t ∈ TT, ∑ j : Fin m, (ASK D N (a t) t (w u j) - (MAIN ell (a t) (w u j)).re)

variable (P : Data H W Top m f) (D : ArithData H) (N : ℕ)
    (ell : AddChar (E0 × H) ℂ → ℂ) (TT : Finset H) (a : H → ℝ)
    (w : H → Fin m → E0 × H → ℝ) (eT : Top ≃ TT) (eP : Fin f ≃ PhiSet (H := H))
    (hid : Ident P D N ell TT a w eT eP)

include hid in
theorem gap_identity (u : H) : gap D N ell TT a w u = P.ASK u - P.Main u := by
  obtain ⟨ha, hw, hγ, hd, hA⟩ := hid
  have hf : (f:ℝ) = ((PhiSet (H := H)).card : ℝ) := by
    exact_mod_cast (show f = (PhiSet (H := H)).card by simpa using Fintype.card_congr eP)
  have he (j : Fin m) : (∑ i, Real.log (P.w u j i)) =
      ∑ i ∈ PhiSet (H := H), Real.log (w u j i) := by
    rw [← Finset.sum_coe_sort (PhiSet (H := H)), ← Equiv.sum_comp eP]
    exact Finset.sum_congr rfl fun _ _ => by rw [hw]
  have hM : P.Main u = ∑ t ∈ TT, ∑ j, (MAIN ell (a t) (w u j)).re := by
    unfold Data.Main
    rw [Finset.sum_comm, ← Finset.sum_coe_sort TT, ← Equiv.sum_comp eT]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha, hγ, hd, hf, he]
    unfold MAIN
    rw [Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  simp only [gap, Finset.sum_sub_distrib, hA, hM]

include hid in
theorem translated_bound (C : Consts) (T2 : Finset H) (hx : 0 < P.x)
    (hbn : BNBounds P T2)
    (hc : ∀ t, P.ASK t - P.Main t ≤ P.x ^ (CErr C * P.ε) * ErrText P) :
    ∀ u, gap D N ell TT a w u ≤ P.x ^ (CErr C * P.ε) *
      errorBracketSizeWindows P.x P.ε (Fintype.card H) TT.card T2.card m P.b P.k P.a := by
  intro u
  rw [gap_identity P D N ell TT a w eT eP hid u]
  refine (hc u).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hx _).le)
  have hT : P.nT = (TT.card:ℝ) := by
    unfold Data.nT
    exact_mod_cast (show Fintype.card Top = TT.card by simpa using Fintype.card_congr eT)
  unfold ErrText errorBracketSizeWindows
  rw [hT]
  gcongr
  · exact hbn.1
  · exact hbn.2

#print axioms each_of_pos_mean
#print axioms spare_mB
#print axioms pointwise
#print axioms gap_identity
#print axioms translated_bound
end Cyrilumi.Translates
end
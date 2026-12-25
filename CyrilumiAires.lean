import CyrilumiImage

/-!
CYRILUMI · 25 décembre 2026 · Intégration de la comparaison des rangs
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Le comptage inclut les égalités au seuil. Les intervalles sont ouverts en zéro.
-/
open MeasureTheory Finset Formalism.HN Module NumberField Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.QuotientHN

def band (a t : ℝ) : ℝ := (Set.Ioc 0 a).indicator (fun _ => (1:ℝ)) t

lemma band_integrable (a : ℝ) : Integrable (band a) volume := by
  unfold band
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

lemma band_area (a : ℝ) : (∫ t, band a t) = max a 0 := by
  unfold band
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc]
  simp

def bands {n : ℕ} (x : Fin n → ℝ) (a t : ℝ) := ∑ j, band (x j-a) t

lemma bands_integrable {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    Integrable (bands x a) volume := by
  unfold bands
  exact integrable_finsetSum _ (fun j _ => band_integrable (x j-a))

lemma bands_area {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∫ t, bands x a t) = ∑ j, max (x j-a) 0 := by
  unfold bands
  rw [integral_finsetSum _ (fun j _ => band_integrable (x j-a))]
  simp only [band_area]

lemma bands_card {n : ℕ} (x : Fin n → ℝ) (a t : ℝ) (ht : 0 < t) :
    bands x a t = ((univ.filter fun j => a+t ≤ x j).card : ℝ) := by
  have he (j : Fin n) : band (x j-a) t = if a+t ≤ x j then (1:ℝ) else 0 := by
    simp only [band, Set.indicator, Set.mem_Ioc, ht, true_and, le_sub_iff_add_le, add_comm t a]
  simp only [bands, he, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem area_of_counts {n m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (s H : ℝ) (N : ℕ)
    (hc : ∀ a : ℝ, (univ.filter fun j => a+H ≤ x j).card ≤
        N * (univ.filter fun j => a ≤ y j).card) :
    (∑ j, max (x j - (s+H)) 0) ≤ (N:ℝ) * ∑ j, max (y j-s) 0 := by
  rw [← bands_area, ← bands_area, ← integral_const_mul]
  apply integral_mono (bands_integrable _ _) ((bands_integrable _ _).const_mul _)
  intro t
  change bands x (s+H) t ≤ (N:ℝ) * bands y s t
  by_cases ht : 0 < t
  · rw [bands_card _ _ _ ht, bands_card _ _ _ ht, add_right_comm s H t]
    exact_mod_cast hc (s+t)
  · simp [bands, band, Set.indicator, ht]

section
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem excess_step_eq (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (s g : ℝ) :
    (∑ j, max (2 * slopeList ρ L j + g - s) 0) =
      2 * score ρ (hnStep ρ L ((s-g)/2)) ((s-g)/2) := by
  let a := (s-g)/2
  have he (u : ℝ) : max (2*u+g-s) 0 = 2 * (max (a-u) 0 + (u-a)) := by
    unfold a
    rcases le_total (2*u+g-s) 0 with h|h
    · rw [max_eq_right h, max_eq_left (show 0 ≤ (s-g)/2-u by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (show (s-g)/2-u ≤ 0 by linarith)]
      ring
  simp only [he, ← mul_sum, sum_add_distrib, cut_value ρ L hL a]
  have hid : (∑ j, (slopeList ρ L j - a)) = score ρ L a := by
    rw [sum_sub_distrib, (polygon_slopes_characterization R V E ρ L hL).2.2.1,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rfl
  rw [hid, sub_add_cancel]
end

section Transport
variable {K V W ι κ I : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype I]

def positiveTotal {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (s g : ℝ) :=
  2 * score ρ (hnStep ρ L ((s-g)/2)) ((s-g)/2)

theorem transport_total
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (f : I → V →ₗ[K] W) (h : ℝ)
    (hmap : ∀ i, A.map ((f i).restrictScalars (𝓞 K)) ≤ B)
    (hht : ∀ i, htMap b X c Y (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ i, f i x = 0) → x = 0) (s : ℝ) :
    positiveTotal (realize b X) A (s+h) (slopeNormalisingConstant K) ≤
      (Fintype.card I : ℝ) * positiveTotal (realize c Y) B s (slopeNormalisingConstant K) := by
  unfold positiveTotal
  rw [← excess_step_eq _ _ (place_lattice_structure _ _ _ b X hX A hA).1,
      ← excess_step_eq _ _ (place_lattice_structure _ _ _ c Y hY B hB).1]
  exact area_of_counts _ _ _ _ _
    (count_normalised b X c Y A B hX hY hA hB f h hmap hht hinj)
end Transport

theorem cost_from_maps (D : D7) (κ W : ℝ) (hRR : D.RRFull)
    {V ι I : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (B : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hB : B.FG)
    (f : I → D.div.RR.V →ₗ[D.what₂.LL] V) (h : ℝ)
    (hmap : ∀ i, D.div.RR.L.map ((f i).restrictScalars (𝓞 D.what₂.LL)) ≤ B)
    (hht : ∀ i, htMap D.div.RR.b D.div.RR.X b X (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span D.what₂.LL (D.div.RR.L : Set D.div.RR.V),
        (∀ i, f i x = 0) → x = 0) :
    quotientCost D κ W ≤
      (Fintype.card I : ℝ) * positiveTotal (realize b X) B (W-κ-h) (slopeNormalisingConstant D.what₂.LL) /
        (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ) := by
  have ht := transport_total D.div.RR.b D.div.RR.X b X D.div.RR.L B D.div_good.1 hX hRR.1 hB
    f h hmap hht hinj (W-κ-h)
  rw [sub_add_cancel] at ht
  rw [quotientCost_primal D κ W hRR]
  exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

#print axioms transport_total
#print axioms cost_from_maps
#print axioms area_of_counts
#print axioms excess_step_eq
end Cyrilumi.QuotientHN
end

import CyrilumiTests

/-!
CYRILUMI · 25 décembre 2026 · Seuil de base et normalisation
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
L'identité de translation des crans vient de Formalism.HN.twist.
Le choix de la métrique est celui de DivisionValues.scaleFrame (κ⁻¹).
Les conditions de la grille, la correction d'idéal et le coût archimédien
sont des entrées. Ce fichier ne construit pas la matrice arithmétique.
-/

open Finset NumberField Module Formalism.HN
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.QuotientHN

variable {K V W ι κ : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]

def kMean (k : InfinitePlace K → ℝ) : ℝ :=
  (1 / (nPl K : ℝ)) * ∑ v, Real.log (k v)

def kFrame (k : InfinitePlace K → ℝ) (X : InfinitePlace K → Matrix ι ι ℂ)
    (v : InfinitePlace K) := (Real.sqrt (k v) : ℂ) • X v

theorem kFrame_invertible (k : InfinitePlace K → ℝ) (hk : ∀ v, 0 < k v)
    (X : InfinitePlace K → Matrix ι ι ℂ) (hX : ∀ v, IsUnit (X v).det) :
    ∀ v, IsUnit (kFrame k X v).det := by
  intro v
  have hc : (Real.sqrt (k v) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hk v)).ne'
  simp only [kFrame, Matrix.det_smul, isUnit_iff_ne_zero]
  exact mul_ne_zero (pow_ne_zero _ hc) (hX v).ne_zero

theorem kFrame_eq (k : InfinitePlace K → ℝ) (X : InfinitePlace K → Matrix ι ι ℂ) :
    kFrame k X = fun v => (((Real.sqrt ((k v)⁻¹))⁻¹ : ℝ) : ℂ) • X v := by
  funext v
  simp [kFrame, Real.sqrt_inv]

theorem kMean_sqrt (k : InfinitePlace K → ℝ) (hk : ∀ v, 0 < k v) :
    (1 / (nPl K : ℝ)) * ∑ v, Real.log (Real.sqrt (k v)) = kMean k / 2 := by
  simp_rw [fun v => Real.log_sqrt (hk v).le]
  rw [← sum_div, kMean]
  ring

variable (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (A : Submodule (𝓞 K) V) (k : InfinitePlace K → ℝ)
    (hX : ∀ v, IsUnit (X v).det) (hA : A.FG) (hk : ∀ v, 0 < k v)

include hX hA hk in
theorem kappa_count (s : ℝ) :
    (univ.filter fun j => s - kMean k ≤ 2 * slopeList (realize b X) A j +
        slopeNormalisingConstant K).card =
    (univ.filter fun j => s ≤ 2 * slopeList (realize b (kFrame k X)) A j +
        slopeNormalisingConstant K).card := by
  have ht := (twist K V ι b X (fun v => Real.sqrt (k v)) hX
    (fun v => Real.sqrt_pos.mpr (hk v)) A hA).2.2.2
  let a := (s-kMean k-slopeNormalisingConstant K)/2
  have he : hnStep (realize b (kFrame k X)) A ((s-slopeNormalisingConstant K)/2) =
      hnStep (realize b X) A a := by
    have hu := ht a
    rw [kMean_sqrt k hk, show a + kMean k / 2 = (s - slopeNormalisingConstant K)/2 by
      unfold a; ring] at hu
    exact hu
  have hx := kFrame_invertible k hk X hX
  have hl := (place_lattice_structure _ _ _ b X hX A hA).1
  have hl' := (place_lattice_structure _ _ _ b (kFrame k X) hx A hA).1
  have fg : (hnStep (realize b X) A a).FG :=
    Submodule.FG.of_le hA (frameB_hnStep _ _ _ _ _ hl a).1.1
  rw [normalised_at _ A hl, normalised_at _ A hl', he]
  exact (place_lattice_structure _ _ _ b X hX _ fg).2.1.trans
    (place_lattice_structure _ _ _ b (kFrame k X) hx _ fg).2.1.symm

include hX hA hk in
theorem kappa_total_le (T : ℝ) :
    positiveTotal (realize b X) A (T-kMean k) (slopeNormalisingConstant K) ≤
    positiveTotal (realize b (kFrame k X)) A T (slopeNormalisingConstant K) := by
  have hx := kFrame_invertible k hk X hX
  have hl := (place_lattice_structure _ _ _ b X hX A hA).1
  have hl' := (place_lattice_structure _ _ _ b (kFrame k X) hx A hA).1
  unfold positiveTotal
  rw [← excess_step_eq _ _ hl, ← excess_step_eq _ _ hl']
  have hu := area_of_counts (fun j => 2 * slopeList (realize b X) A j + slopeNormalisingConstant K)
    (fun j => 2 * slopeList (realize b (kFrame k X)) A j + slopeNormalisingConstant K)
    T (-kMean k) 1 (fun s => by
      rw [one_mul, ← sub_eq_add_neg]
      exact (kappa_count b X A k hX hA hk s).le)
  simpa only [Nat.cast_one, one_mul, sub_eq_add_neg] using hu

variable (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (hY : ∀ v, IsUnit (Y v).det)

/-- Le premier terme est la pente maximale du réseau auxiliaire, et non de la source.
Les deux termes de la somme des valuations sont majorés séparément. -/
theorem grid_bound {EM IP U F G D C a q T : ℝ}
    (hu : U ≤ EM) (hf : F ≤ IP) (ha : a ≤ G) (hq : q ≤ D/2)
    (hc : C ≤ U + 2*(a+q)) (ht : EM + IP + 2*(G + D/2) ≤ T) :
    C + F ≤ T := by linarith

include hX hA hk hY in
theorem base_via_tests {m : ℕ} (B : Fin m → Submodule (𝓞 K) W)
    (hB : ∀ j, (B j).FG) (f : Fin m → V →ₗ[K] W) (z : Fin m → W →ₗ[K] K)
    (p : Fin m → ℝ) (T : ℝ)
    (hmap : ∀ j, A.map ((f j).restrictScalars (𝓞 K)) ≤ B j)
    (hp : ∀ j, muMaxDef c Y (B j) + htMap b (kFrame k X) c Y (f j) ≤ p j)
    (hi : ∀ x ∈ Submodule.span K (A : Set V), (∀ j, z j (f j x) = 0) → x = 0) :
    positiveTotal (realize b X) A (T-kMean k) (slopeNormalisingConstant K) ≤
      (finrank ℚ K : ℝ) * ∑ j, max (p j-T) 0 :=
  (kappa_total_le b X A k hX hA hk T).trans
    (degree_from_tests b (kFrame k X) c Y A B (kFrame_invertible k hk X hX) hY hA hB
      f z p hmap hp hi T)

include hX hA hk hY in
/-- Cas uniforme. Une matrice injective suffit, sans hypothèse sur muMax de A. -/
theorem base_zero (B : Submodule (𝓞 K) W) (hB : B.FG) (f : V →ₗ[K] W)
    (hmap : A.map (f.restrictScalars (𝓞 K)) ≤ B) (hi : Function.Injective f)
    (EM IP U G D a q T : ℝ) (hu : U ≤ EM) (hf : htMap b (kFrame k X) c Y f ≤ IP)
    (ha : a ≤ G) (hq : q ≤ D/2) (hc : muMaxDef c Y B ≤ U + 2*(a+q))
    (ht : EM + IP + 2*(G + D/2) ≤ T) :
    positiveTotal (realize b X) A (T-kMean k) (slopeNormalisingConstant K) = 0 := by
  let e := Fintype.equivFin κ
  let z : Fin (Fintype.card κ) → W →ₗ[K] K := fun j => c.coord (e.symm j)
  have hz : ∀ x ∈ Submodule.span K (A : Set V), (∀ j, z j (f x) = 0) → x = 0 := by
    intro x _ h
    apply hi
    rw [map_zero]
    apply c.ext_elem
    intro i
    simpa [z, Basis.coord_apply] using h (e i)
  have hp := grid_bound hu hf ha hq hc ht
  have h := base_via_tests b X A k hX hA hk c Y hY (fun _ => B) (fun _ => hB)
    (fun _ => f) z (fun _ => T) T (fun _ => hmap) (fun _ => hp) hz
  simp only [sub_self, max_self, sum_const_zero, mul_zero] at h
  apply le_antisymm h
  unfold positiveTotal
  rw [← excess_step_eq _ _ (place_lattice_structure _ _ _ b X hX A hA).1]
  exact sum_nonneg fun _ _ => le_max_right _ _

#print axioms kappa_count
#print axioms kappa_total_le
#print axioms grid_bound
#print axioms base_via_tests
#print axioms base_zero
end Cyrilumi.QuotientHN
end

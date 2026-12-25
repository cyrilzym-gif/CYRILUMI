import CyrilumiAires

/-!
CYRILUMI · 25 décembre 2026 · Tests individuels pour l'excès de base
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Le coût affecté à chaque coordonnée concerne la carte du bloc entier.
On ne demande pas de borne sur la norme de la forme coordonnée.
-/
open Finset NumberField Module Formalism.HN
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.QuotientHN

variable {K V W ι κ : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {m : ℕ}

theorem rank_of_visible (A P : Submodule (𝓞 K) V) (hp : P ≤ A)
    (u : Fin m → V →ₗ[K] K) (p : Fin m → ℝ) (s : ℝ)
    (hi : ∀ x ∈ Submodule.span K (A : Set V), (∀ j, u j x = 0) → x = 0)
    (hz : ∀ j, p j < s → ∀ x ∈ P, u j x = 0) :
    rkK P ≤ (univ.filter fun j => s ≤ p j).card := by
  let J := univ.filter (fun j => s ≤ p j)
  let U := Submodule.span K (P : Set V)
  let F : U →ₗ[K] (J → K) := LinearMap.pi fun j => (u j.val).comp U.subtype
  have hh : ∀ x : U, F x = 0 → x = 0 := by
    intro x h
    apply Subtype.ext
    have hu : U ≤ Submodule.span K (A : Set V) := Submodule.span_mono hp
    apply hi _ (hu x.property)
    intro j
    by_cases hj : s ≤ p j
    · exact congrFun h (⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩ : J)
    · have hker : U ≤ LinearMap.ker (u j) :=
        Submodule.span_le.mpr (fun z hz' => hz j (lt_of_not_ge hj) z hz')
      exact hker x.property
  have inj : Function.Injective F := by
    intro x y he
    exact sub_eq_zero.mp (hh _ (by rw [map_sub, he, sub_self]))
  have h := LinearMap.finrank_le_finrank_of_injective (f := F) inj
  rw [Module.finrank_pi, Fintype.card_coe] at h
  exact h

variable (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (A : Submodule (𝓞 K) V) (B : Fin m → Submodule (𝓞 K) W)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : ∀ j, (B j).FG)
    (f : Fin m → V →ₗ[K] W) (z : Fin m → W →ₗ[K] K) (p : Fin m → ℝ)
    (hmap : ∀ j, A.map ((f j).restrictScalars (𝓞 K)) ≤ B j)
    (hprice : ∀ j, muMaxDef c Y (B j) + htMap b X c Y (f j) ≤ p j)
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ j, z j (f j x) = 0) → x = 0)

include hX hY hA hB hmap hprice hinj in
theorem count_from_tests (s : ℝ) :
    (univ.filter (fun j => s ≤ 2 * slopeList (realize b X) A j +
        slopeNormalisingConstant K)).card ≤ finrank ℚ K *
        (univ.filter fun j => s ≤ p j).card := by
  let a := (s-slopeNormalisingConstant K)/2
  let P := hnStep (realize b X) A a
  have hL := (place_lattice_structure _ _ _ b X hX A hA).1
  have hs := frameB_hnStep _ _ _ _ A hL a
  have hp : P ≤ A := hs.1.1
  have fg : P.FG := Submodule.FG.of_le hA hp
  rw [normalised_at _ A hL, (place_lattice_structure _ _ _ b X hX P fg).2.1]
  apply Nat.mul_le_mul_left
  apply rank_of_visible A P hp (fun j => (z j).comp (f j)) p s hinj
  intro j hj x hx
  have hz : P.map ((f j).restrictScalars (𝓞 K)) = ⊥ := by
    by_contra hn
    have hne : P ≠ ⊥ := by
      intro he
      exact hn (by rw [he, Submodule.map_bot])
    have hm := hs.2.1 hne
    change (s-slopeNormalisingConstant K)/2 ≤ muMin (realize b X) P at hm
    have hu := ((slope_inequality_mean K V ι W κ b X c Y hX hY (f j) P fg hn).2
      (B j) (hB j) (le_trans (Submodule.map_mono hp) (hmap j))).1
    rw [frameB_muMinDef] at hu
    linarith only [hu, hm, hprice j, hj]
  have hzero : (f j) x = 0 := by
    have hmem : (f j) x ∈ P.map ((f j).restrictScalars (𝓞 K)) := Submodule.mem_map_of_mem hx
    rw [hz, Submodule.mem_bot] at hmem
    exact hmem
  simp [hzero]

include hX hY hA hB hmap hprice hinj in
theorem degree_from_tests (T : ℝ) :
    positiveTotal (realize b X) A T (slopeNormalisingConstant K) ≤
      (finrank ℚ K : ℝ) * ∑ j, max (p j-T) 0 := by
  unfold positiveTotal
  rw [← excess_step_eq _ _ (place_lattice_structure _ _ _ b X hX A hA).1]
  have hc := area_of_counts (fun j => 2 * slopeList (realize b X) A j +
      slopeNormalisingConstant K) p T 0 (finrank ℚ K) (fun s => by
        rw [add_zero]
        exact count_from_tests b X c Y A B hX hY hA hB f z p hmap hprice hinj s)
  rw [add_zero] at hc
  exact hc

#print axioms rank_of_visible
#print axioms count_from_tests
#print axioms degree_from_tests
end Cyrilumi.QuotientHN
end

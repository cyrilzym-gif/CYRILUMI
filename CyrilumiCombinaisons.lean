import CyrilumiAires

/-!
CYRILUMI · 25 décembre 2026 · Combinaisons après le passage au cran
Cyril Szymanski avec ChatGPT et Codex. Variante de CyrilumiImage et
CyrilumiAires. Les applications f sont les seules soumises aux contraintes
de hauteur et d'intégralité. On compte les coordonnées de F, famille
séparante dans le sous-espace vectoriel engendré par les f.
-/

open Finset NumberField Module Formalism.HN
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.QuotientHN

variable {K V W ι κ I J : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]


theorem span_ev (f : J → V →ₗ[K] W) (F : V →ₗ[K] W)
    (hF : F ∈ Submodule.span K (Set.range f)) (x : V)
    (Z : Submodule K W) (he : ∀ j, f j x ∈ Z) : F x ∈ Z := by
  let e : (V →ₗ[K] W) →ₗ[K] W :=
    { toFun := fun u => u x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs : Submodule.span K (Set.range f) ≤ Z.comap e := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j,rfl⟩
    exact he j
  exact hs hF

theorem rank_in_span [Fintype I] [FiniteDimensional K W]
    (A P : Submodule (𝓞 K) V) (T : Submodule (𝓞 K) W)
    (f : I → V →ₗ[K] W) (hp : P ≤ A)
    (hf : ∀ i, ∀ x ∈ P, f i x ∈ Submodule.span K (T : Set W))
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ i, f i x = 0) → x = 0) :
    rkK P ≤ Fintype.card I * rkK T := by
  let U := Submodule.span K (P : Set V)
  let Z := Submodule.span K (T : Set W)
  have he (i : I) : U ≤ Z.comap (f i) := by
    refine Submodule.span_le.mpr (fun x hx => ?_)
    change f i x ∈ Submodule.span K (T : Set W)
    exact hf i x hx
  let F : U →ₗ[K] (I → Z) := LinearMap.pi
    (fun i => ((f i).comp U.subtype).codRestrict Z (fun x => he i x.property))
  have hi : Function.Injective F := by
    intro x y heq
    apply Subtype.ext
    apply sub_eq_zero.mp
    have hu : U ≤ Submodule.span K (A : Set V) := Submodule.span_mono hp
    apply hinj _ (hu (U.sub_mem x.property y.property))
    intro i
    rw [map_sub]
    apply sub_eq_zero.mpr
    exact congrArg (fun z : I → Z => (z i : W)) heq
  have hr : finrank K U ≤ finrank K (I → Z) :=
    LinearMap.finrank_le_finrank_of_injective (f := F) hi
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
  exact hr

variable [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG)

variable [Fintype I] (f : J → V →ₗ[K] W) (h : ℝ)
    (hmap : ∀ j, A.map ((f j).restrictScalars (𝓞 K)) ≤ B)
    (hht : ∀ j, htMap b X c Y (f j) ≤ h)
    (F : I → V →ₗ[K] W) (hmix : ∀ i, F i ∈ Submodule.span K (Set.range f))
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ i, F i x = 0) → x = 0)

include hX hY hA hB hmap hht hmix hinj in
theorem step_span_rank (a : ℝ) :
    rk (realize b X) (hnStep (realize b X) A (a+h/2)) ≤
      Fintype.card I * rk (realize c Y) (hnStep (realize c Y) B a) := by
  have : FiniteDimensional K W := Module.Finite.of_basis c
  let P := hnStep (realize b X) A (a+h/2)
  let T := hnStep (realize c Y) B a
  have hp : P ≤ A :=
    (frameB_hnStep _ _ _ _ A (place_lattice_structure _ _ _ b X hX A hA).1 (a+h/2)).1.1
  have ht : T ≤ B :=
    (frameB_hnStep _ _ _ _ B (place_lattice_structure _ _ _ c Y hY B hB).1 a).1.1
  have hr := rank_in_span A P T F hp (fun i x hx => by
    apply span_ev f (F i) (hmix i)
    intro j
    apply Submodule.subset_span
    exact image_step b X c Y A B hX hY hA hB (f j) a h (hmap j) (hht j)
      (Submodule.mem_map_of_mem hx)) hinj
  have hp' := (place_lattice_structure _ _ _ b X hX P (Submodule.FG.of_le hA hp)).2.1
  have ht' := (place_lattice_structure _ _ _ c Y hY T (Submodule.FG.of_le hB ht)).2.1
  change rk (realize b X) P ≤ Fintype.card I * rk (realize c Y) T
  rw [hp', ht', mul_left_comm (Fintype.card I)]
  exact Nat.mul_le_mul_left _ hr

include hX hY hA hB hmap hht hmix hinj in
theorem count_span (s : ℝ) :
    (univ.filter (fun j => s + h ≤ 2 * slopeList (realize b X) A j +
        slopeNormalisingConstant K)).card ≤ Fintype.card I *
      (univ.filter (fun j => s ≤ 2 * slopeList (realize c Y) B j +
        slopeNormalisingConstant K)).card := by
  rw [normalised_at _ A (place_lattice_structure _ _ _ b X hX A hA).1,
      normalised_at _ B (place_lattice_structure _ _ _ c Y hY B hB).1,
      show (s + h - slopeNormalisingConstant K) / 2 =
        (s - slopeNormalisingConstant K)/2 + h/2 by ring]
  exact step_span_rank b X c Y A B hX hY hA hB f h hmap hht F hmix hinj _

include hX hY hA hB hmap hht hmix hinj in
theorem transport_span (s : ℝ) :
    positiveTotal (realize b X) A (s+h) (slopeNormalisingConstant K) ≤
      (Fintype.card I : ℝ) * positiveTotal (realize c Y) B s (slopeNormalisingConstant K) := by
  unfold positiveTotal
  rw [← excess_step_eq _ _ (place_lattice_structure _ _ _ b X hX A hA).1,
      ← excess_step_eq _ _ (place_lattice_structure _ _ _ c Y hY B hB).1]
  exact area_of_counts _ _ _ _ _
    (count_span b X c Y A B hX hY hA hB f h hmap hht F hmix hinj)

#print axioms span_ev
#print axioms rank_in_span
#print axioms step_span_rank
#print axioms count_span
#print axioms transport_span
end Cyrilumi.QuotientHN
end

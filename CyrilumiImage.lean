import CyrilumiPrimal

/-!
CYRILUMI · 25 décembre 2026 · Transport des crans par une famille de cartes
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.

L'argument de pente minimale pour une carte est déjà utilisé dans la
formalisation Alpöge–Claude (TheoremFSharp.lean, l. 292–296). Voir aussi
H. Chen, Positive degree and arithmetic bigness, § 2.5. Le présent module
réunit plusieurs cartes dont seule l'injectivité conjointe est requise.
Les bornes de hauteur individuelles et les inclusions de réseaux sont des
hypothèses. Aucune construction arithmétique de ces cartes n'est affirmée ici.
-/

open Finset NumberField Module Formalism.HN
open Formalism.HermitianLatticesTheory (realize)

noncomputable section
namespace Cyrilumi.QuotientHN

variable {K V W ι κ I : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- Les applications restreintes aux espaces engendrés donnent une injection
dans un produit. Une composante peut être nulle. -/
theorem rank_of_maps [Fintype I] [FiniteDimensional K W]
    (A P : Submodule (𝓞 K) V) (T : Submodule (𝓞 K) W)
    (f : I → V →ₗ[K] W) (hp : P ≤ A)
    (hf : ∀ i, P.map ((f i).restrictScalars (𝓞 K)) ≤ T)
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ i, f i x = 0) → x = 0) :
    rkK P ≤ Fintype.card I * rkK T := by
  let U := Submodule.span K (P : Set V)
  let Z := Submodule.span K (T : Set W)
  have he (i : I) : U ≤ Z.comap (f i) := by
    refine Submodule.span_le.mpr (fun x hx => ?_)
    change f i x ∈ Submodule.span K (T : Set W)
    apply Submodule.subset_span
    exact hf i (Submodule.mem_map_of_mem hx)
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

include hX hY hA hB in
/-- Les hauteurs de ces cartes font intervenir le logarithme du carré de la
norme. Le décalage sur les pentes réelles est la moitié de la hauteur. -/
theorem image_step (φ : V →ₗ[K] W) (a h : ℝ)
    (hmap : A.map (φ.restrictScalars (𝓞 K)) ≤ B)
    (hht : htMap b X c Y φ ≤ h) :
    (hnStep (realize b X) A (a + h/2)).map (φ.restrictScalars (𝓞 K)) ≤
      hnStep (realize c Y) B a := by
  let P := hnStep (realize b X) A (a + h/2)
  let ψ := φ.restrictScalars (𝓞 K)
  have hp := frameB_hnStep _ _ _ _ A (place_lattice_structure _ _ _ b X hX A hA).1 (a+h/2)
  have hm : P.map ψ ≤ B := le_trans (Submodule.map_mono hp.1.1) hmap
  by_cases hz : P.map ψ = ⊥
  · exact hz.le.trans bot_le
  have hn : P ≠ ⊥ := by
    intro he
    exact hz (by rw [he, Submodule.map_bot])
  have hs := hp.2.1 hn
  have hfg : P.FG := Submodule.FG.of_le hA hp.1.1
  have hmu := (slope_inequality_mean K V ι W κ b X c Y hX hY φ P hfg hz).1
  rw [frameB_muMinDef, frameB_muMinDef] at hmu
  have hm' : a ≤ muMin (realize c Y) (P.map (φ.restrictScalars (𝓞 K))) := by
    change a + h/2 ≤ muMin (realize b X) P at hs
    linarith only [hs,hmu,hht]
  exact (frameB_hnStep _ _ _ _ B (place_lattice_structure _ _ _ c Y hY B hB).1 a).2.2.1
    _ hm hz hm'

variable [Fintype I] (f : I → V →ₗ[K] W) (h : ℝ)
    (hmap : ∀ i, A.map ((f i).restrictScalars (𝓞 K)) ≤ B)
    (hht : ∀ i, htMap b X c Y (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span K (A : Set V), (∀ i, f i x = 0) → x = 0)

include hX hY hA hB hmap hht hinj in
/-- Comparaison des rangs réels. La hauteur est contrôlée séparément pour
chaque carte. Le nombre de cartes multiplie le rang disponible. -/
theorem step_real_rank (a : ℝ) :
    rk (realize b X) (hnStep (realize b X) A (a+h/2)) ≤
      Fintype.card I * rk (realize c Y) (hnStep (realize c Y) B a) := by
  have : FiniteDimensional K W := Module.Finite.of_basis c
  let P := hnStep (realize b X) A (a+h/2)
  let T := hnStep (realize c Y) B a
  have hp : P ≤ A :=
    (frameB_hnStep _ _ _ _ A (place_lattice_structure _ _ _ b X hX A hA).1 (a+h/2)).1.1
  have ht : T ≤ B :=
    (frameB_hnStep _ _ _ _ B (place_lattice_structure _ _ _ c Y hY B hB).1 a).1.1
  have hr := rank_of_maps A P T f hp
    (fun i => image_step b X c Y A B hX hY hA hB (f i) a h (hmap i) (hht i)) hinj
  have hp' := (place_lattice_structure _ _ _ b X hX P (Submodule.FG.of_le hA hp)).2.1
  have ht' := (place_lattice_structure _ _ _ c Y hY T (Submodule.FG.of_le hB ht)).2.1
  change rk (realize b X) P ≤ Fintype.card I * rk (realize c Y) T
  rw [hp', ht', mul_left_comm (Fintype.card I)]
  exact Nat.mul_le_mul_left _ hr

/-- Seuil dans les unités normalisées. Une égalité au seuil est comptée. -/
theorem normalised_at {R M E : Type} [Ring R] [AddCommGroup M] [Module R M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : M →+ E) (L : Submodule R M) (hL : IsLat ρ L) (s g : ℝ) :
    (univ.filter (fun j => s ≤ 2 * slopeList ρ L j + g)).card =
      rk ρ (hnStep ρ L ((s-g)/2)) := by
  rw [← (polygon_slopes_characterization R M E ρ L hL).2.1 ((s-g)/2)]
  apply congrArg Finset.card
  refine Finset.filter_congr (fun j _ => ?_)
  constructor <;> intro hj <;> linarith only [hj]

include hX hY hA hB hmap hht hinj in
/-- Les seuils de la source et du but sont exprimés en pentes normalisées.
La constante de normalisation est commune aux deux réseaux. -/
theorem count_normalised (s : ℝ) :
    (univ.filter (fun j => s + h ≤ 2 * slopeList (realize b X) A j +
        slopeNormalisingConstant K)).card ≤ Fintype.card I *
      (univ.filter (fun j => s ≤ 2 * slopeList (realize c Y) B j +
        slopeNormalisingConstant K)).card := by
  rw [normalised_at _ A (place_lattice_structure _ _ _ b X hX A hA).1,
      normalised_at _ B (place_lattice_structure _ _ _ c Y hY B hB).1,
      show (s + h - slopeNormalisingConstant K) / 2 =
        (s - slopeNormalisingConstant K)/2 + h/2 by ring]
  exact step_real_rank b X c Y A B hX hY hA hB f h hmap hht hinj _

#print axioms image_step
#print axioms rank_of_maps
#print axioms step_real_rank
#print axioms count_normalised
end Cyrilumi.QuotientHN
end

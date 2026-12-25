import CyrilumiProfils
import CyrilumiCombinaisons

/-!
CYRILUMI · Passage aux quotients des espaces engendrés par les crans
Cyril Szymanski avec ChatGPT et Codex. Les quotients de ce fichier sont
sur le corps de nombres. Ils n'ont besoin d'aucune métrique.
-/
open Finset NumberField Module Formalism.HN
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Paliers
open Cyrilumi.QuotientHN

section Linear
variable {K V W I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I]

theorem rank_generated [FiniteDimensional K V] [FiniteDimensional K W]
    (F : I → V →ₗ[K] W) (hg : ∀ U : Submodule K W, (∀ i x, F i x ∈ U) → ∀ y, y ∈ U) :
    finrank K W ≤ Fintype.card I * finrank K V := by
  classical
  let L : (I → V) →ₗ[K] W := ∑ i, F i ∘ₗ LinearMap.proj (φ := fun _ : I => V) i
  have hs : Function.Surjective L := by
    intro y
    change y ∈ LinearMap.range L
    refine hg _ ?_ y
    intro i x
    refine ⟨fun j => if j = i then x else 0, ?_⟩
    unfold L
    rw [LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [LinearMap.proj_apply]
    · intro j _ hji
      simp [LinearMap.proj_apply,hji]
    · simp
  have hr : finrank K W ≤ finrank K (I → V) :=
    LinearMap.finrank_le_finrank_of_surjective (f := L) hs
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hr
  exact hr

theorem codim_generated [FiniteDimensional K V] [FiniteDimensional K W]
    (P : Submodule K V) (Q : Submodule K W) (F : I → V →ₗ[K] W)
    (hf : ∀ i, P ≤ Q.comap (F i))
    (hg : ∀ U : Submodule K W, (∀ i x, F i x ∈ U) → ∀ y, y ∈ U) :
    (finrank K W : ℝ) - (finrank K Q : ℝ) ≤
      (Fintype.card I:ℝ) * ((finrank K V : ℝ) - (finrank K P : ℝ)) := by
  let T (i : I) := P.mapQ Q (F i) (hf i)
  have gen : ∀ U : Submodule K (W ⧸ Q), (∀ i x, T i x ∈ U) → ∀ y, y ∈ U := by
    intro U hU y
    obtain ⟨v,rfl⟩ := Q.mkQ_surjective y
    exact hg (U.comap Q.mkQ) (fun i x => hU i (P.mkQ x)) v
  have h := rank_generated T gen
  have hp : (finrank K (V ⧸ P) : ℝ) + (finrank K P : ℝ) = (finrank K V : ℝ) := by
    exact_mod_cast P.finrank_quotient_add_finrank
  have hq : (finrank K (W ⧸ Q) : ℝ) + (finrank K Q : ℝ) = (finrank K W : ℝ) := by
    exact_mod_cast Q.finrank_quotient_add_finrank
  rw [← hq, ← hp, add_sub_cancel_right, add_sub_cancel_right]
  exact_mod_cast h
end Linear

section Transport
variable {K V W ι κ I J : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype I]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)

/-- Les cartes simples passent aux crans avant la formation des combinaisons.
La génération par les images passe ensuite au quotient. -/
theorem codim_step (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (hsp : Submodule.span K (A : Set V) = ⊤)
    (hsp' : Submodule.span K (B : Set W) = ⊤)
    (f : J → V →ₗ[K] W) (h : ℝ)
    (hmap : ∀ j, A.map ((f j).restrictScalars (𝓞 K)) ≤ B)
    (hht : ∀ j, htMap b X c Y (f j) ≤ h)
    (F : I → V →ₗ[K] W) (hmix : ∀ i, F i ∈ Submodule.span K (Set.range f))
    (hg : ∀ U : Submodule K W, (∀ i x, F i x ∈ U) → ∀ y, y ∈ U) (t g : ℝ) :
    rDim (realize c Y) B - dimCut (realize c Y) B g (t-h) ≤
      (Fintype.card I:ℝ) * (rDim (realize b X) A - dimCut (realize b X) A g t) := by
  haveI : FiniteDimensional K V := Module.Finite.of_basis b
  haveI : FiniteDimensional K W := Module.Finite.of_basis c
  let a := (t-h-g)/2
  let P := hnStep (realize b X) A (a+h/2)
  let Q := hnStep (realize c Y) B a
  obtain ⟨h0,h0',_⟩ := place_lattice_structure _ _ _ b X hX A hA
  obtain ⟨h1,h1',_⟩ := place_lattice_structure _ _ _ c Y hY B hB
  have hp : P ≤ A := (frameB_hnStep _ _ _ _ A h0 (a+h/2)).1.1
  have hq : Q ≤ B := (frameB_hnStep _ _ _ _ B h1 a).1.1
  have hp' := (place_lattice_structure _ _ _ b X hX P (Submodule.FG.of_le hA hp)).2.1
  have hq' := (place_lattice_structure _ _ _ c Y hY Q (Submodule.FG.of_le hB hq)).2.1
  have hdim : (rkK B : ℝ) - (rkK Q : ℝ) ≤
      (Fintype.card I:ℝ)*((rkK A : ℝ)-(rkK P : ℝ)) := by
    unfold rkK
    rw [hsp,hsp',finrank_top,finrank_top]
    refine codim_generated _ _ F ?_ hg
    intro i
    refine Submodule.span_le.mpr fun x hx => ?_
    change F i x ∈ Submodule.span K (Q : Set W)
    apply span_ev f (F i) (hmix i)
    intro j
    apply Submodule.subset_span
    exact image_step b X c Y A B hX hY hA hB (f j) a h (hmap j) (hht j)
      (Submodule.mem_map_of_mem hx)
  unfold rDim dimCut
  rw [show (t-g)/2 = a+h/2 by unfold a; ring]
  change (rk (realize c Y) B : ℝ) - (rk (realize c Y) Q : ℝ) ≤
    (Fintype.card I:ℝ) * ((rk (realize b X) A : ℝ) - (rk (realize b X) P : ℝ))
  rw [h0',h1',hp',hq']
  simp only [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg (finrank ℚ K) : (0:ℝ) ≤ _)]

end Transport
#print axioms rank_generated
#print axioms codim_generated
#print axioms codim_step
end Cyrilumi.Paliers
end

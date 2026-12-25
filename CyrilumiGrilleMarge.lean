import CyrilumiProfils
import CyrilumiBase

/-!
CYRILUMI · Excès moyen et déplacement du seuil de la grille
Cyril Szymanski avec ChatGPT et Codex. Conventions de pente de la
formalisation d'Alpöge et Claude, ab0b7522. Le seuil déplacé ne coûte
que sur les directions au-dessus du seuil initial.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.HermitianLatticesTheory (realize)
open Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.Paliers

theorem gain_shift (x : Profile ℝ) (hw : ∀ z ∈ x, 0 ≤ z.2)
    (s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    gain x s ≤ gain x (s+a) + a * above x s ∧ above x s ≤ mass x := by
  induction x with
  | nil => simp [gain,above,mass,total]
  | cons z zs ih =>
    obtain ⟨hl,hr⟩ := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    have hz := hw z (List.mem_cons_self ..)
    have h : (if s ≤ z.1 then z.1-s else 0) ≤
        (if s+a ≤ z.1 then z.1-(s+a) else 0) + a * (if s ≤ z.1 then 1 else 0) := by
      split_ifs <;> linarith
    have hh := mul_le_mul_of_nonneg_left h hz
    have h1 : (if s ≤ z.1 then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
    have hu := mul_le_mul_of_nonneg_left h1 hz
    simp only [gain, above, mass, total] at hl hr ⊢
    constructor
    · linarith only [hh,hl]
    · linarith only [hu,hr]

section
variable {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (A : Submodule R V)

theorem shift_rank (hA : IsLat ρ A) (hr : 0 < rDim ρ A)
    (g s : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    avgExcess ρ A g s ≤ avgExcess ρ A g (s+a) + a * (dimCut ρ A g s / rDim ρ A) ∧
    dimCut ρ A g s / rDim ρ A ≤ 1 := by
  obtain ⟨x,hw,hm,_,hu,_,he⟩ := hn_profile ρ A hA hr g
  simpa only [hm,hu,he] using gain_shift x hw s ha
end

section
variable {K V W ι κ : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [StarRing K] [IsTotallyComplex K] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (A : Submodule (𝓞 K) V) (k : InfinitePlace K → ℝ)
    (hX : ∀ v, IsUnit (X v).det) (hA : A.FG) (hk : ∀ v, 0 < k v)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (hY : ∀ v, IsUnit (Y v).det)

include hX hA hk hY in
theorem grid_with_slack (hr : 0 < rDim (realize b X) A)
    (B : Submodule (𝓞 K) W) (hB : B.FG) (f : V →ₗ[K] W)
    (hmap : A.map (f.restrictScalars (𝓞 K)) ≤ B) (hi : Function.Injective f)
    (EM IP U G D a q T η : ℝ) (hu : U ≤ EM) (hf : htMap b (kFrame k X) c Y f ≤ IP)
    (ha : a ≤ G) (hq : q ≤ D/2) (hc : muMaxDef c Y B ≤ U + 2*(a+q))
    (hη : 0 ≤ η) (ht : EM + IP + 2*(G + D/2) ≤ T+η) :
    avgExcess (realize b X) A (slopeNormalisingConstant K) (T-kMean k) ≤
       η * (dimCut (realize b X) A (slopeNormalisingConstant K) (T-kMean k) /
        rDim (realize b X) A) ∧
    avgExcess (realize b X) A (slopeNormalisingConstant K) (T-kMean k) ≤ η := by
  have hz := base_zero b X A k hX hA hk c Y hY B hB f hmap hi
    EM IP U G D a q (T+η) hu hf ha hq hc ht
  have hL := (place_lattice_structure _ _ _ b X hX A hA).1
  obtain ⟨h,hh⟩ := shift_rank (realize b X) A hL hr (slopeNormalisingConstant K) (T-kMean k) hη
  rw [show T-kMean k+η = T+η-kMean k by ring] at h
  have hzero : avgExcess (realize b X) A (slopeNormalisingConstant K) (T+η-kMean k) = 0 := by
    unfold avgExcess
    rw [hz, zero_div]
  rw [hzero,zero_add] at h
  exact ⟨h,h.trans (mul_le_of_le_one_right hη hh)⟩
end

#print axioms gain_shift
#print axioms shift_rank
#print axioms grid_with_slack
end Cyrilumi.Paliers
end

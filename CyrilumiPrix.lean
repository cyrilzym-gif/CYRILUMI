import CyrilumiNiveauxGrille

/-!
CYRILUMI · 25 décembre 2026 · Choix du seuil pour des tests à coûts distincts
Cyril Szymanski avec ChatGPT et Codex. L'optimalité concerne une famille de
majorants, pour une liste de prix donnée et des applications fixées.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN Cyrilumi.Variation

variable {m : ℕ}

def envelope (p : Fin m → ℝ) (c q z u : ℝ) :=
  c * (∑ j, max (p j - u) 0) + q * (u + z)

def balanced (p : Fin m → ℝ) (c q u : ℝ) :=
  c * ((univ.filter fun j => u < p j).card : ℝ) ≤ q ∧
  q ≤ c * ((univ.filter fun j => u ≤ p j).card : ℝ)

private theorem partial_sum (p : Fin m → ℝ) (u v : ℝ) (S : Finset (Fin m))
    (hi : ∀ j ∈ S, u ≤ p j) (ho : ∀ j ∉ S, p j ≤ u) :
    (S.card : ℝ) * (u - v) ≤ (∑ j, max (p j - v) 0) - (∑ j, max (p j - u) 0) := by
  classical
  have he : (S.card : ℝ) * (u - v) = ∑ j : Fin m, if j ∈ S then u-v else 0 := by
    rw [← sum_filter]
    have h : univ.filter (fun j => j ∈ S) = S := by ext; simp
    rw [h,sum_const,nsmul_eq_mul]
  rw [he,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  split
  · next h =>
      rw [max_eq_left (sub_nonneg.mpr (hi j h))]
      linarith only [le_max_left (p j-v) 0]
  · next h =>
      rw [max_eq_right (sub_nonpos.mpr (ho j h)),sub_zero]
      exact le_max_right _ _

theorem optimal (p : Fin m → ℝ) (c q z u : ℝ) (hc : 0 ≤ c)
    (hb : balanced p c q u) (v : ℝ) :
    envelope p c q z u ≤ envelope p c q z v := by
  unfold envelope
  rcases le_total u v with h|h
  · have hs := partial_sum p u v (univ.filter fun j => u < p j)
      (fun j hj => (mem_filter.mp hj).2.le)
      (fun j hj => le_of_not_gt fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩))
    linarith only [mul_le_mul_of_nonneg_left hs hc, mul_le_mul_of_nonneg_right hb.1 (sub_nonneg.mpr h)]
  · have hs := partial_sum p u v (univ.filter fun j => u ≤ p j)
      (fun j hj => (mem_filter.mp hj).2)
      (fun j hj => le_of_not_ge fun h' => hj (mem_filter.mpr ⟨mem_univ _,h'⟩))
    linarith only [mul_le_mul_of_nonneg_left hs hc, mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr h)]

/-- Le majorant gagne strictement sur deux choix usuels de seuil. -/
theorem example_prices :
    let p : Fin 3 → ℝ := ![0,2,10]
    balanced p (1/3) (1/2) 2 ∧
    envelope p (1/3) (1/2) 0 2 = 11/3 ∧
    envelope p (1/3) (1/2) 0 0 = 4 ∧
    envelope p (1/3) (1/2) 0 10 = 5 := by
  have h1 : (univ.filter fun j : Fin 3 => (2:ℝ) < ![(0:ℝ),2,10] j) = {2} := by
    ext j; fin_cases j <;> norm_num <;> decide
  have h2 : (univ.filter fun j : Fin 3 => (2:ℝ) ≤ ![(0:ℝ),2,10] j) = {1,2} := by
    ext j; fin_cases j <;> norm_num <;> decide
  have h3 : ({1,2} : Finset (Fin 3)).card = 2 := by decide
  norm_num [balanced,envelope,Fin.sum_univ_succ,h1,h2,h3]

def coeff (D : D7) (n : ℕ) :=
  ((n : ℝ) * (finrank ℚ D.what₂.LL : ℝ)) /
    (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L : ℝ)

variable (D : D7) (hr : D.RRFull)
    {V ι I : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (A : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (f : I → D.div.RR.V →ₗ[D.what₂.LL] V) (h : ℝ)
    (hmap : ∀ i, D.div.RR.L.map ((f i).restrictScalars (𝓞 D.what₂.LL)) ≤ A)
    (hht : ∀ i, htMap D.div.RR.b D.div.RR.X b X (f i) ≤ h)
    (hinj : ∀ x ∈ Submodule.span D.what₂.LL (D.div.RR.L : Set D.div.RR.V),
        (∀ i, f i x = 0) → x = 0)

include hr hX hA hmap hht hinj in
theorem test_envelope (E : D7) (he : Adapts D E) (R u : ℝ)
    {W κ : Type} [AddCommGroup W] [Module D.what₂.LL W] [Module (𝓞 D.what₂.LL) W]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL W] [Fintype κ] [DecidableEq κ]
    (k : InfinitePlace D.what₂.LL → ℝ) (hk : ∀ v, 0 < k v)
    (c : Basis κ D.what₂.LL W) (Y : InfinitePlace D.what₂.LL → Matrix κ κ ℂ)
    (hY : ∀ v, IsUnit (Y v).det) (B : Fin m → Submodule (𝓞 D.what₂.LL) W)
    (hB : ∀ j, (B j).FG) (g : Fin m → V →ₗ[D.what₂.LL] W)
    (z : Fin m → W →ₗ[D.what₂.LL] D.what₂.LL)
    (p : Fin m → ℝ)
    (hg : ∀ j, A.map ((g j).restrictScalars (𝓞 D.what₂.LL)) ≤ B j)
    (hp : ∀ j, muMaxDef c Y (B j) + htMap b (kFrame k X) c Y (g j) ≤ p j)
    (hi : ∀ x ∈ Submodule.span D.what₂.LL (A : Set V), (∀ j, z j (g j x) = 0) → x = 0) :
    bill E R ≤ envelope p (coeff D (Fintype.card I)) (share (profile D) (frame E - R))
      (frame E + h - kMean k - R) u := by
  have hb := base_via_tests b X A k hX hA hk c Y hY B hB g z p u hg hp hi
  refine le_trans (signed_from_other D hr b X A hX hA f h hmap hht hinj E he R (u - kMean k)) ?_
  have htr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (Fintype.card I)))
    (Nat.cast_nonneg (rk (realize D.div.RR.b D.div.RR.X) D.div.RR.L))
  unfold envelope coeff rankCharge
  refine add_le_add (htr.trans (le_of_eq ?_)) (le_of_eq ?_)
  · ring
  · ring

#print axioms optimal
#print axioms example_prices
#print axioms test_envelope
end Cyrilumi.Passage
end
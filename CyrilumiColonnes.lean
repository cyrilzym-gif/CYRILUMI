import CyrilumiNiveauxGrille

/-!
CYRILUMI · 25 décembre 2026 · Hauteur par coordonnée
Cyril Szymanski avec ChatGPT et Codex. L'orthogonalité et la contraction
des blocs sont utilisées sous la forme d'inégalités scalaires. Les cartes
linéaires et les estimations de leurs normes sont des entrées.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.HermitianLatticesTheory (realize)
noncomputable section
namespace Cyrilumi.Passage
open Cyrilumi.QuotientHN

theorem single_column {S : Type} [Fintype S] (G h₀ h₁ a y : ℝ) (e : ℕ) (u v : S → ℝ)
    (hg : 1 ≤ G) (hh : 0 ≤ h₀) (h0 : h₀ ≤ G) (h1 : h₁ ≤ G)
    (hs : ∑ i, u i ≤ G^2 * h₁ * y^2)
    (hc : ∀ i, v i ≤ u i)
    (ht : a^2 ≤ h₀ * G^(2*e) * ∑ i, v i) :
    a^2 ≤ G^(2*e+4) * y^2 := by
  have hp : 0 ≤ G := by linarith
  have h01 : h₀*h₁ ≤ G^2 := by
    calc
      _ ≤ h₀*G := mul_le_mul_of_nonneg_left h1 hh
      _ ≤ G*G := mul_le_mul_of_nonneg_right h0 hp
      _ = _ := by ring
  calc
    _ ≤ h₀ * G^(2*e) * (G^2 * h₁ * y^2) :=
      ht.trans (mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ => hc i).trans hs) (by positivity))
    _ = h₀*h₁ * (G^(2*e) * G^2 * y^2) := by ring
    _ ≤ G^2 * (G^(2*e) * G^2 * y^2) := mul_le_mul_of_nonneg_right h01 (by positivity)
    _ = _ := by rw [pow_add G (2*e) 4]; ring

theorem height_column {K V W ι κ : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (f : V →ₗ[K] W) (G : ℝ) (hg : 1 ≤ G) (a : ℕ)
    (hn : ∀ v, opNormAt b X c Y v f ^ 2 ≤ G ^ a) :
    htMap b X c Y f ≤ (a:ℝ) * Real.log G := by
  have hp : 0 ≤ (a:ℝ) * Real.log G := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hg)
  have he (v : InfinitePlace K) :
      Real.log (opNormAt b X c Y v f ^ 2) ≤ (a:ℝ) * Real.log G := by
    rcases (sq_nonneg (opNormAt b X c Y v f)).eq_or_lt with hz|hz
    · rw [← hz, Real.log_zero]
      exact hp
    · exact (Real.log_le_log hz (hn v)).trans (Real.log_pow G a).le
  unfold htMap
  by_cases h : nPl K = 0
  · rw [h,Nat.cast_zero,div_zero,zero_mul]
    exact hp
  have hd : (nPl K : ℝ) ≠ 0 := by exact_mod_cast h
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => he v) (by positivity)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change 1 / (nPl K : ℝ) * ((nPl K : ℝ) * _) ≤ _
  rw [← mul_assoc,one_div,inv_mul_cancel₀ hd,one_mul]

variable (D : D7) (hr : D.RRFull)
    {V ι I : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V] [Fintype ι] [DecidableEq ι] [Fintype I]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (A : Submodule (𝓞 D.what₂.LL) V) (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (f : I → D.div.RR.V →ₗ[D.what₂.LL] V)
    (hmap : ∀ i, D.div.RR.L.map ((f i).restrictScalars (𝓞 D.what₂.LL)) ≤ A)
    (hinj : ∀ x ∈ Submodule.span D.what₂.LL (D.div.RR.L : Set D.div.RR.V),
        (∀ i, f i x = 0) → x = 0)

include hr hX hA hmap hinj in
theorem transfer_columns (G : ℝ) (hg : 1 ≤ G) (e : ℕ)
    (hn : ∀ i v, opNormAt D.div.RR.b D.div.RR.X b X v (f i) ^ 2 ≤ G^(2*e+4)) (T : ℝ) :
    positiveTotal (realize D.div.RR.b D.div.RR.X) D.div.RR.L
      (T + ((2*e+4:ℕ):ℝ) * Real.log G) (slopeNormalisingConstant D.what₂.LL) ≤
    (Fintype.card I : ℝ) * positiveTotal (realize b X) A T (slopeNormalisingConstant D.what₂.LL) :=
  transport_total D.div.RR.b D.div.RR.X b X D.div.RR.L A D.div_good.1 hX hr.1 hA
    f _ hmap (fun i => height_column _ _ _ _ (f i) G hg (2*e+4) (hn i)) hinj T

#print axioms single_column
#print axioms height_column
#print axioms transfer_columns
end Cyrilumi.Passage
end
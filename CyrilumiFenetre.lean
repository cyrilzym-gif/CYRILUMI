import CyrilumiBase
import CyrilumiCommun

/-!
CYRILUMI · 25 décembre 2026 · Effet des bornes de taille sur H1 et H9
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Le coefficient 256 provient de (2b)^8, avec k ≥ 2 dans SizeG.
Les conditions de transport de degré et les données de taille
sont des hypothèses des théorèmes ci-dessous.
-/

open Finset Formalism.HN
noncomputable section
namespace Cyrilumi.QuotientHN

theorem shift_positive {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (hl : IsLat ρ L) (T g u : ℝ) (hu : 0 ≤ u) :
    positiveTotal ρ L (T-u) g ≤ positiveTotal ρ L T g + u * (rk ρ L : ℝ) := by
  unfold positiveTotal
  rw [← excess_step_eq _ _ hl, ← excess_step_eq _ _ hl]
  have h (x : ℝ) : max (x - (T-u)) 0 ≤ max (x-T) 0 + u := by
    exact max_le (by linarith only [le_max_left (x-T) (0:ℝ)])
      (add_nonneg (le_max_right _ _) hu)
  have he : u * (rk ρ L : ℝ) = ∑ _j : Fin (rk ρ L), u := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [he, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => h _

theorem small_delta (b k fr g δ : ℝ) (hb : 1 ≤ b) (hk : 2 ≤ k)
    (hfr : 0 ≤ fr) (ht : 72 * fr ≤ b^6) (hg : (k*b)^8 ≤ g)
    (hd : δ = 8 * fr / g) :
    0 ≤ δ ∧ 2304 * δ * b^2 ≤ 1 := by
  have hb0 : 0 < b := by linarith
  have hmin : (2*b)^8 ≤ g := le_trans
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hk hb0.le) 8) hg
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hmin
  rw [hd]
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hg0, one_mul]
  calc
    _ = 256 * (72 * fr) * b^2 := by ring
    _ ≤ 256 * (b^6) * b^2 := by gcongr
    _ = (2*b)^8 := by ring
    _ ≤ g := hmin

theorem delta_coarse {δ b : ℝ} (hb : 1 ≤ b) (hd : 0 ≤ δ) (hw : 2304 * δ * b^2 ≤ 1) :
    11 * δ ≤ 1 := by
  have h : 1 ≤ b^2 := one_le_pow₀ hb
  nlinarith only [hw, hd, mul_le_mul_of_nonneg_left h hd]

theorem margin96 {δ b Q E : ℝ} (hb : 1 ≤ b) (hd : 0 ≤ δ)
    (hw : 2304 * δ * b^2 ≤ 1) (hQ : Q ≤ 3*b^2) (he : E ≤ 5*b) :
    3*δ*(Q+E) ≤ 1/96 := by
  have hsum : Q+E ≤ 8*b^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hsum hd,hw]

theorem rank_ratio {r S N p δ : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (hd : 11*δ ≤ 1)
    (hmin : (1-δ)*p*r ≤ S) (hmax : N ≤ (1+δ)*p) :
    5*N*r ≤ 6*S := by
  have h : 5*N ≤ 6*((1-δ)*p) := by
    linarith only [mul_le_mul_of_nonneg_right hd hp, hmax]
  linarith only [mul_le_mul_of_nonneg_right h hr,hmin]

theorem target_six {b r S N p δ E D : ℝ} (hb : 1 ≤ b) (hd : 0 ≤ δ)
    (hw : 2304 * δ * b^2 ≤ 1) (hr : 0 ≤ r) (hs : 0 < S) (hp : 0 ≤ p)
    (hmin : (1-δ)*p*r ≤ S) (hmax : N ≤ (1+δ)*p)
    (he : 0 ≤ E) (he' : E ≤ 5*b) (hcost : D*S ≤ N*r*E) : D ≤ 6*b := by
  have h := rank_ratio hr hp (delta_coarse hb hd hw) hmin hmax
  apply le_of_mul_le_mul_right _ hs
  linarith only [hcost, mul_le_mul_of_nonneg_right h he, mul_le_mul_of_nonneg_right he' hs.le]

open Cyrilumi.Transfert in
theorem mean96 (xs : List (Transfert.Part ℝ)) {δ b m n μ₀ μ₁ B L Q E : ℝ}
    (ok : ∀ z ∈ xs, admissible δ z)
    (hb : 1 ≤ b) (hd : 0 ≤ δ) (hw : 2304*δ*b^2 ≤ 1)
    (hr : 0 < mass base xs) (hm : degree base xs = m*mass base xs)
    (hn : degree Transfert.Part.w xs = n*mass Transfert.Part.w xs)
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : n ≤ μ₁ + 3*L)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ 3*b^2) (hcut : B-μ₀+4*L ≤ Q)
    (he : 0 ≤ E) (he' : E ≤ 5*b)
    (hbase : excess base (B+L) xs ≤ E * mass base xs) :
    -μ₁ ≤ -μ₀ + 1/96 + 6*L := by
  have hd3 : 3*δ ≤ 1 := by linarith [delta_coarse hb hd hw]
  have hx := move_cut (B := B+L) (m := m) xs (fun z hz => (ok z hz).1) hQ (by linarith)
  have hv : excess base m xs ≤ (Q+E)*mass base xs := by linarith
  have hm' := (direct xs ok hd hd3 (add_nonneg hQ he) hr hm hn hv).2
  linarith only [hm', h₀, h₁, margin96 hb hd hw hQ' he']

#print axioms shift_positive
#print axioms small_delta
#print axioms margin96
#print axioms rank_ratio
#print axioms target_six
#print axioms mean96
end Cyrilumi.QuotientHN
end

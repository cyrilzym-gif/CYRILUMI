/-!
CYRILUMI public standalone selection, 2026-12-15.
Mathematical antecedent: twinheterodox, Three simplifications in the
Alpoge-Claude argument for Dirichlet GRH, Proposition 2.1 (2026-11-21).
https://hexagonmath.org/2611.00828v1
Lean formalisation with substantial AI assistance; see AI-ASSISTANCE.md.
SPDX-License-Identifier: MIT
-/
import Mathlib

/-! CYRILUMI IV. Numerical assembly, with arithmetic estimates exposed as inputs. -/
open Finset
noncomputable section
namespace Cyrilumi

def loss (p R : ℝ) := p * R / (p + R)

theorem loss_mono {p U R : ℝ} (hp : 0 ≤ p) (hpU : p ≤ U) (hR : 0 < R) :
    loss p R ≤ loss U R := by
  unfold loss
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpU) (sq_nonneg R)]

theorem loss_le_left {p R : ℝ} (hp : 0 ≤ p) (hR : 0 < R) : loss p R ≤ p := by
  unfold loss
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg p]



/-- Strong form of III.346, then monotonicity in the spread. -/
theorem translate_upper {s μ p U R g δ b : ℝ} (hp : 0 ≤ p) (hpU : p ≤ U)
    (hR : 0 < R) (hg : 0 ≤ g) (hd : δ ≤ 1/2) (hb : g*R ≤ 6*b)
    (hf : s - (1-δ)⁻¹ * (4*loss p R + g*R) ≤ μ) :
    s ≤ μ + 8*loss U R + 12*b := by
  have hd' : 0 < 1-δ := by linarith
  have hi : (1-δ)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hd']; linarith
  have hpos : 0 ≤ 4*loss p R + g*R := by
    unfold loss; positivity
  have hprod := mul_le_mul_of_nonneg_right hi hpos
  linarith [loss_mono hp hpU hR]

/-- III.343, III.346 and the prime sum imply the rational version of M7. -/
theorem m7 {P G M s μ K₀ Lavg MLo LoP U R b : ℝ}
    (hl : G + μ - M - K₀ - Lavg ≤ s)
    (hu : s ≤ μ + 8*loss U R + 12*b)
    (hp : P-G ≤ LoP) (hL : Lavg ≤ MLo) :
    P-M ≤ K₀+LoP+MLo+8*loss U R+12*b := by linarith

/-- Reapply the frame with majorants h' i = mean i - q. The premise 'frame'
is uniform in all legitimate choices of majorants, as in M4 / TheoremFRational. -/
theorem centered_m7 {I : Type*} (height mean top : I → ℝ)
    {P G M μ μmin K₀ MLo LoP U R g δ b : ℝ}
    (hword : ∀ i, G+μ-M-K₀-MLo ≤ mean i-height i)
    (hinternal : ∀ i, top i-mean i ≤ U)
    (hrange : G+μ-M-K₀-MLo - μmin ≤ R)
    (hp : P-G ≤ LoP) (hU : 0 ≤ U) (hR : 0 < R)
    (hg : 0 ≤ g) (hd : δ ≤ 1/2) (hb : g*R ≤ 6*b)
    (frame : ∀ (h' : I → ℝ) (q : ℝ),
      (∀ i, height i ≤ h' i) → (∀ i, mean i - h' i = q) →
      (∀ i, top i - h' i ≤ q+U) → q-μmin ≤ R →
      q - (1-δ)⁻¹*(4*loss U R + g*R) ≤ μ) :
    P-M ≤ K₀+LoP+MLo+8*loss U R+12*b := by
  let q := G+μ-M-K₀-MLo
  have hf := frame (fun i => mean i-q) q
    (fun i => by dsimp [q]; linarith [hword i]) (fun i => by ring)
    (fun i => by linarith [hinternal i]) hrange
  have hq := translate_upper hU le_rfl hR hg hd hb hf
  dsimp [q] at hq
  linarith

def assemblyConstant (K : ℝ) := 27*K^2 + 78*K + 21

/-- Unabsorbed M8 for the centered path. D and L are z^Cabs and z^eL. -/
theorem centered_m8 {P M K₀ LoP MLo U R b E K z D L J : ℝ}
    (hK : 0 ≤ K) (hE : 0 ≤ E) (hU : 0 ≤ U) (hR : 0 < R)
    (h1 : 1 ≤ J) (hz : z ≤ J) (hD : D ≤ J) (hL : L ≤ J)
    (hK₀ : K₀ ≤ (10*K*z + K*D + K)*E) (hP : LoP ≤ K*L*E)
    (hML : MLo ≤ (K^2*L + 2*K^2*z + K+1)*E)
    (hUi : U ≤ (6*K*z+K)*E+MLo) (hb : b ≤ E)
    (h7 : P-M ≤ K₀+LoP+MLo+8*loss U R+12*b) :
    P-M ≤ assemblyConstant K * J * E := by
  have hraw : P-M ≤ (58*K*z+18*K^2*z+K*D+(K+9*K^2)*L+18*K+21)*E := by
    linarith [loss_le_left hU hR]
  apply hraw.trans
  apply mul_le_mul_of_nonneg_right _ hE
  unfold assemblyConstant
  nlinarith [mul_nonneg (by positivity : 0 ≤ 58*K+18*K^2) (sub_nonneg.mpr hz),
    mul_nonneg hK (sub_nonneg.mpr hD),
    mul_nonneg (by positivity : 0 ≤ K+9*K^2) (sub_nonneg.mpr hL),
    mul_nonneg (by positivity : 0 ≤ 18*K+21) (sub_nonneg.mpr h1)]

/-- The three terms of III.359. Here d = 1/δ, t = n/|T|, r = z^(1/8),
and A is the sum of the first two geometric terms. -/
theorem four_terms {E B d t z r A m kOverN2 : ℝ}
    (hz : 1 ≤ z) (hr : 1 ≤ r) (hd0 : 0 ≤ d) (hd : d ≤ z)
    (ht : t ≤ 2*r) (hA : 0 ≤ A)
    (hm : 0 ≤ m) (hk : 0 ≤ kOverN2)
    (he : E/B = 2*d*A + 4*t*d*z*m + 2*t*z^2*kOverN2) :
    E/B ≤ 8*(r*z^2)*(A+m+kOverN2) := by
  have hz0 : 0 ≤ z := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hzz : z ≤ z^2 := by nlinarith [mul_nonneg hz0 (sub_nonneg.mpr hz)]
  have hrr : z^2 ≤ r*z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg z)]
  have h1 : 2*d ≤ 8*(r*z^2) := by linarith
  have h2 : 4*t*d*z ≤ 8*(r*z^2) := calc
    _ ≤ 4*(2*r)*z*z := by gcongr
    _ = _ := by ring
  have h3 : 2*t*z^2 ≤ 8*(r*z^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg z), mul_nonneg hr0 (sq_nonneg z)]
  rw [he]
  linarith [mul_le_mul_of_nonneg_right h1 hA, mul_le_mul_of_nonneg_right h2 hm,
    mul_le_mul_of_nonneg_right h3 hk]

/-- M9 uses a common majorant over the hosts. -/
theorem mean_normalized {I : Type*} [Fintype I] [Nonempty I] (excess : I → ℝ)
    {B E A Z S : ℝ} (hB : 0 < B) (hA : 0 ≤ A)
    (hm : ∀ i, excess i ≤ A*E) (hdiv : E/B ≤ 8*Z*S) :
    ((∑ i, excess i)/(Fintype.card I : ℝ))/B ≤ 8*A*Z*S := by
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : (∑ i, excess i)/(Fintype.card I : ℝ) ≤ A*E := by
    apply (div_le_iff₀ hn).2
    calc _ ≤ ∑ _ : I, A*E := sum_le_sum fun i _ => hm i
         _ = _ := by simp [mul_comm]
  calc _ ≤ (A*E)/B := div_le_div_of_nonneg_right h hB.le
       _ = A*(E/B) := by ring
       _ ≤ A*(8*Z*S) := mul_le_mul_of_nonneg_left hdiv hA
       _ = _ := by ring

#print axioms centered_m7
#print axioms centered_m8
#print axioms four_terms
#print axioms mean_normalized
end Cyrilumi

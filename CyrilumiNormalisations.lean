import CyrilumiJauges
import CyrilumiIdentification

/-!
CYRILUMI · Les trois normalisations du passage
Cyril Szymanski avec ChatGPT et Codex. L'égalité des deux moyennes reprend
l'argument de RecBridge.meanEmb_eq_meanLog d'Alpöge et Claude, ab0b7522.
La constante de groupe est celle de IndefiniteEpsilonOperator.la.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions
open Cyrilumi.QuotientHN Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.Blocs

theorem log_group {G : Type} [Group G] [Fintype G] (H H₀ : Subgroup G) :
    0 ≤ indexHeight (Nat.card H) (Nat.card H₀) (Nat.card H) ∧
    indexHeight (Nat.card H) (Nat.card H₀) (Nat.card H) ≤
      4 * Real.log (Fintype.card G) := by
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype H₀ := Fintype.ofFinite H₀
  let h := (Nat.card H : ℝ)
  let k := (Nat.card H₀ : ℝ)
  let g := (Fintype.card G : ℝ)
  have a : 1 ≤ h := Nat.one_le_cast.mpr Nat.card_pos
  have b : 1 ≤ k := Nat.one_le_cast.mpr Nat.card_pos
  have ha : h ≤ g := by
    unfold h g
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ H.subtype_injective)
  have hb : k ≤ g := by
    unfold k g
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ H₀.subtype_injective)
  have hc : 1 ≤ h * k * h^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le a b) (one_le_pow₀ a)
  have hh : h * k * h^2 ≤ g^4 := by
    have hg : 0 ≤ g := by linarith
    have hk : 0 ≤ k := by linarith
    calc h * k * h^2 ≤ g * g * g^2 := by gcongr
         _ = _ := by ring
  refine ⟨Real.log_nonneg hc, ?_⟩
  have hx := Real.log_le_log (zero_lt_one.trans_le hc) hh
  rw [Real.log_pow] at hx
  push_cast at hx
  exact hx

theorem log_mean {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (k : InfinitePlace K → ℝ) (g : (K →+* ℂ) → ℝ)
    (ht : ∀ σ, g σ = Real.log (k (InfinitePlace.mk σ))) :
    (∑ σ, g σ) / (finrank ℚ K : ℝ) = kMean k := by
  classical
  have hsum : (∑ σ, g σ) = 2 * ∑ v, Real.log (k v) := by
    rw [← sum_fiberwise univ (fun σ : K →+* ℂ => InfinitePlace.mk σ) g, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    have he : ∀ σ ∈ univ.filter (fun σ : K →+* ℂ => InfinitePlace.mk σ = v),
        g σ = Real.log (k v) := by
      intro σ h
      rw [ht, (mem_filter.mp h).2]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq,
      InfinitePlace.mult, if_neg (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v))]
    norm_num
  have hpos : (0:ℝ) < (nPl K : ℝ) := by
    unfold nPl
    exact_mod_cast Fintype.card_pos
  unfold kMean
  rw [hsum, ← nPl_two_mul K]
  field_simp

theorem kappa_eq {eps : ℝ} (Fm : FamP eps) {x : ℝ} (i : Fm.Ix x)
    (k : InfinitePlace (Fm.D x i).what₂.LL → ℝ)
    (hk : ∀ σ, (Fm.X x i).kapR σ = k (InfinitePlace.mk σ)) :
    kappaAt Fm x i = kMean k := by
  exact log_mean k _ (fun σ => congrArg Real.log (hk σ))

/-- Gain de la réserve de la clause Qb. On utilise le budget commun au
lieu d'estimer séparément le coût du rang et celui des grandes pentes. -/
theorem combine_losses {δ Q Λ H E : ℝ} (hd : 0 ≤ δ) (hΛ : 0 ≤ Λ)
    (hH : H ≤ 4*Λ) (hQ : 3*δ*Q ≤ 1) (he : E ≤ 24*Λ) :
    H + 3*δ*(Q-28*Λ) + (1+3*δ)*E ≤ 1 + 28*Λ := by
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+3*δ by positivity)
  linarith only [hh,hH,hQ,mul_nonneg hd hΛ]

theorem exact_budget {δ Q Λ H E : ℝ} (hd : 0 ≤ δ) :
    H + 3*δ*(Q-28*Λ) + (1+3*δ)*E ≤ 1 + 28*Λ ↔
      E ≤ 28*Λ + (1-H-3*δ*Q)/(1+3*δ) := by
  conv_rhs => rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 1+3*δ)]
  constructor <;> intro h <;> linarith only [h]

#print axioms combine_losses
#print axioms exact_budget
#print axioms log_group
#print axioms log_mean
#print axioms kappa_eq
end Cyrilumi.Blocs
end

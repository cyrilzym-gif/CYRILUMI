import CyrilumiTaillePremiers

/-!
CYRILUMI · Échelle commune de la base et du groupe de niveau
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.

Référence des données : formalisation d’Alpöge et Claude, ab0b7522,
Formalism/SharpRestriction/{ElevenLe,ParConsts}.lean. Comparer les lemmes
RpowLeExpRpowEventually.lean (lignes 8–22) et LogLevelGroupLeAndLevelLarge.lean
(lignes 9–87) dans Development/AbelianVarietyTheory/Proofs/GlobalInterpolation.
Le calcul ci-dessous utilise la borne plus grossière f ≤ k et compare
les deux termes séparément à b² et b sur le même intervalle final.
Il ne suppose aucune famille de transfert, ni aucune borne de pente.
-/
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
namespace Cyrilumi.Cotes.Representations

variable {eps : ℝ} {D : D7}

/-- Toute puissance fixe est dominée par b, uniformément en l'indice du point. -/
theorem power_by_scale (Fm : FamP eps) (E : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Fm.x1 < x ∧ ∀ i : Fm.Ix x, x ^ E ≤ (Fm.L x i).sc.b := by
  obtain ⟨i₀⟩ := Fm.Ix_zero
  have he : 0 < eps := (Fm.L_eps 0 i₀) ▸ (Fm.L 0 i₀).sc.eps_pos
  have hab := (isLittleO_rpow_exp_atTop (E / eps)).bound one_pos
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.mp ((tendsto_rpow_atTop he).eventually hab)
  refine ⟨max t (max 1 (Fm.x1 + 1)), fun x hx => ?_⟩
  obtain ⟨hxt,hx1,hxf⟩ := (show t ≤ x ∧ 1 ≤ x ∧ Fm.x1 + 1 ≤ x by
    simpa only [max_le_iff] using hx)
  have hf : Fm.x1 < x := by linarith only [hxf]
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  refine ⟨hf,fun i => ?_⟩
  unfold Scale.b Scale.L
  rw [Fm.L_x x i hf, Fm.L_eps x i]
  have hb := ht x hxt
  rw [← Real.rpow_mul hx0, mul_div_cancel₀ _ he.ne', one_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _), abs_of_pos (Real.exp_pos _)] at hb
  exact hb

private theorem gl_bound (r g : ℕ) (hg : 0 < g) :
    Nat.card (GL (Fin r) (ZMod g)) ≤ g ^ (r*r) := by
  letI : NeZero g := ⟨hg.ne'⟩
  calc
    _ ≤ Nat.card (Matrix (Fin r) (Fin r) (ZMod g)) :=
      Nat.card_le_card_of_injective _ Units.val_injective
    _ = _ := by
      change Nat.card (Fin r → Fin r → ZMod g) = _
      simp [Nat.card_fun, pow_mul]

/-- Le seul majorant de taille du groupe demandé ici repose sur SizeK et SizeG. -/
theorem level_log_poly (L : SizeData₂ D) (hK : SizeK L) (hG : SizeG L) :
    lam0 D ≤ 8 * L.sc.x ^ (16 : ℕ) := by
  have hx := L.sc.one_lt_alt.le
  have hx0 : 0 < L.sc.x := one_pos.trans_le hx
  have he := L.sc.eps_lt
  have hk : (D.R.k : ℝ) ≤ L.sc.x ^ (5 : ℕ) := by
    refine hK.2.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by unfold szTh; push_cast; linarith only [he])
  have hf : (D.R.f : ℝ) ≤ L.sc.x ^ (5 : ℕ) := by
    have hh : D.R.f ≤ D.R.k := D.R.f_le_k
    exact le_trans (by exact_mod_cast hh) hk
  have hr : (D.R.r : ℝ) ≤ 2 * L.sc.x ^ (5 : ℕ) := by
    have hh : D.R.r ≤ 2 * D.R.k := by
      have := D.R.m_add_three_le_k
      unfold Ranks.r
      omega
    exact le_trans (by exact_mod_cast hh) (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2))
  have hl (j : Fin 2) : Real.log (D.host.g j : ℝ) ≤ L.sc.x := by
    refine (hG j j).2.2.trans ?_
    unfold Scale.L szTh
    rw [← Real.rpow_add hx0]
    exact (Real.rpow_le_rpow_of_exponent_le hx
      (show L.sc.eps / 100 + L.sc.eps ≤ 1 by linarith only [he])).trans_eq (Real.rpow_one _)
  have hg (j : Fin 2) : 0 < D.host.g j := (D.host.g_prime j).pos
  have hcard : D.what₂.restRowsFiniteGroupCard ≤
      (D.host.g 0 * D.host.g 1) ^ (D.R.r * D.R.r * D.R.f) := by
    rw [D.nd.restN_card_levelGroup_eq, Fin.prod_univ_two, mul_pow,
      pow_mul _ (D.R.r * D.R.r), pow_mul _ (D.R.r * D.R.r)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (gl_bound _ _ (hg 0)) _)
      (Nat.pow_le_pow_left (gl_bound _ _ (hg 1)) _)
  have hc : (D.what₂.restRowsFiniteGroupCard : ℝ) ≤
      ((D.host.g 0 : ℝ) * D.host.g 1) ^ (D.R.r * D.R.r * D.R.f) := by exact_mod_cast hcard
  have hpos : (0:ℝ) < D.what₂.restRowsFiniteGroupCard := by
    exact_mod_cast D.what₂.restRowsFiniteGroupCard_pos
  have hp (j : Fin 2) : (0:ℝ) < D.host.g j := by exact_mod_cast hg j
  have hsum : Real.log (D.host.g 0 : ℝ) + Real.log (D.host.g 1 : ℝ) ≤ 2 * L.sc.x := by
    linarith only [hl 0, hl 1]
  have hn := add_nonneg (Real.log_natCast_nonneg (D.host.g 0))
    (Real.log_natCast_nonneg (D.host.g 1))
  unfold lam0
  refine (Real.log_le_log hpos hc).trans ?_
  rw [Real.log_pow, Real.log_mul (hp 0).ne' (hp 1).ne']
  push_cast
  calc
    _ ≤ (2 * L.sc.x ^ (5 : ℕ)) * (2 * L.sc.x ^ (5 : ℕ)) *
        L.sc.x ^ (5 : ℕ) * (2 * L.sc.x) :=
      mul_le_mul (mul_le_mul (mul_le_mul hr hr (Nat.cast_nonneg _) (by positivity))
        hf (Nat.cast_nonneg _) (by positivity)) hsum hn (by positivity)
    _ = _ := by ring

/-- Les deux comparaisons valent pour les mêmes points, à partir d'un seul seuil. -/
theorem common_scale_strong (Fm : FamP eps) (A : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Fm.x1 < x ∧ ∀ i : Fm.Ix x,
      x ^ A * (Fm.L x i).sc.b ≤ (Fm.L x i).sc.b ^ 2 ∧
      28 * lam0 (Fm.D x i) ≤ (Fm.L x i).sc.b := by
  obtain ⟨t,h⟩ := power_by_scale Fm (max A 17)
  refine ⟨max t 224,fun x hx => ?_⟩
  obtain ⟨hxf,hb⟩ := h x (le_of_max_le_left hx)
  have h224 := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith only [h224]
  have hx0 := zero_le_one.trans hx1
  refine ⟨hxf,fun i => ?_⟩
  have he {a : ℝ} (ha : a ≤ max A 17) : x ^ a ≤ (Fm.L x i).sc.b :=
    (Real.rpow_le_rpow_of_exponent_le hx1 ha).trans (hb i)
  constructor
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (he (le_max_left _ _)) (Real.exp_pos _).le
  · have hl := level_log_poly (Fm.L x i) (Fm.sizes x hxf i).2.2.1 (sizeG_of_family Fm hxf i)
    rw [Fm.L_x x i hxf] at hl
    have h17 : x ^ (17 : ℕ) ≤ (Fm.L x i).sc.b := by
      rw [← Real.rpow_natCast]
      exact he (by push_cast; exact le_max_right _ _)
    calc
      _ ≤ 224 * x ^ (16 : ℕ) := by linarith only [hl]
      _ ≤ x * x ^ (16 : ℕ) := mul_le_mul_of_nonneg_right h224 (by positivity)
      _ = x ^ (17 : ℕ) := by ring
      _ ≤ _ := h17

theorem common_scale (Fm : FamP eps) (A : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, Fm.x1 < x ∧ ∀ i : Fm.Ix x,
      x ^ A * (Fm.L x i).sc.b ≤ (Fm.L x i).sc.b ^ 8 ∧
      28 * lam0 (Fm.D x i) ≤ (Fm.L x i).sc.b ^ 8 := by
  obtain ⟨t,h⟩ := common_scale_strong Fm A
  refine ⟨t,fun x hx => ⟨(h x hx).1,fun i => ?_⟩⟩
  have hb : 1 ≤ (Fm.L x i).sc.b :=
    Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans (Fm.L x i).sc.one_lt_alt.le) _)
  obtain ⟨ht,hg⟩ := (h x hx).2 i
  exact ⟨ht.trans (pow_le_pow_right₀ hb (by norm_num)),hg.trans (le_self_pow₀ hb (by norm_num))⟩

#print axioms power_by_scale
#print axioms gl_bound
#print axioms level_log_poly
#print axioms common_scale_strong
#print axioms common_scale
end Cyrilumi.Cotes.Representations
end

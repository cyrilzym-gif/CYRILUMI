import CyrilumiEchelleCommune
import CyrilumiJauges
import CyrilumiCotes

/-!
CYRILUMI · Borne supérieure uniforme du prix après normalisation
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.

Dans le cadre d’Alpöge et Claude, révision ab0b7522, on utilise les définitions de
Formalism/LocalRingCardinality/DataParams₂.lean et DataArith.lean, les inégalités
de Formalism/SharpRestriction/Divisibility/SlopeExcess/ConstRankBaseLePolyFourth.lean
et le contrôle de Fo déjà repris dans CyrilumiJauges. Pour le comptage de T2,
comparer Formalism/SharpRestriction/Divisibility/WeightDegreeSizes.lean, 2239–2248.

Le résultat borne le membre de droite de la contrainte de prix. Il sert à
contrôler la réserve quand la contrainte est établie. Il ne prouve pas cette
contrainte par une majoration de son membre de droite.
-/

open Finset Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Cyrilumi.Portee

noncomputable section
namespace Cyrilumi.Cotes.Representations
variable {eps : ℝ} {D : D7} {L : SizeData₂ D}

/-- Une majoration par le rang de base suffit pour le nombre de places T2. -/
private theorem t2_budget (D : D7) : (D.host.T2.card : ℝ) ≤ D.R.f := by
  have hs : D.host.T2 ⊆ Finset.range D.R.n0 := by
    intro s hs
    apply Finset.mem_range.mpr
    have hu : 1 ≤ 4 * D.host.Lw := by have := D.host.two_le_Lw; omega
    exact (Nat.le_mul_of_pos_left s hu).trans_lt (D.host.second_set_range s hs)
  have hc := Finset.card_le_card hs
  rw [Finset.card_range] at hc
  have hf : D.R.n0 ≤ D.R.f := by
    have := D.R.cyclic_order_le_exponent
    unfold Ranks.f Ranks.n
    omega
  exact_mod_cast hc.trans hf

/-- Pour x assez grand, les polynômes de rang sont dominés par b. -/
private theorem rank_budgets (hn : SizeN L) (hp : szPol L ≤ L.sc.b) :
    0 ≤ L.B0 + L.Nc ∧ L.B0 + L.Nc ≤ 2 * L.sc.b ^ 4 := by
  have hx := L.sc.one_lt_alt.le
  have hx0 := one_pos.trans_le hx
  have hl := sc_L_pos L
  have hb : 0 ≤ L.sc.b := (Real.exp_pos _).le
  have hf := (f_le L).trans hp
  have hk := (k_le L).trans hp
  have hm := (m_le L).trans hp
  have hL := (L_le L).trans hp
  have htn := (t2_budget D).trans hf
  have hlN : L.sc.L ≤ (D.R.n : ℝ) := by
    refine le_trans ?_ hn.1
    unfold Scale.L szTh
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith only [L.sc.eps_pos])
  have hn1 : 1 ≤ (D.R.n : ℝ) :=
    (Real.one_le_rpow hx L.sc.eps_pos.le).trans hlN
  have hr : 1 ≤ rankBudget D.R L.sc.x L.sc.eps := by
    unfold rankBudget
    rw [Real.rpow_neg hx0.le, ← div_eq_mul_inv]
    exact (one_le_div hl).mpr hlN
  have hd := one_le_mul_of_one_le_of_one_le hn1 hr
  have hB : 0 ≤ L.B0 ∧ L.B0 ≤ L.sc.b ^ 4 := by
    change 0 ≤ (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L ∧
      (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L ≤ L.sc.b ^ 4
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ L.sc.b * L.sc.b * L.sc.b * L.sc.b := by gcongr
      _ = _ := by ring
  have hN : 0 ≤ L.Nc ∧ L.Nc ≤ L.sc.b ^ 4 := by
    let num := (D.host.T2.card : ℝ) * D.R.k * L.sc.b * L.sc.L
    have hn0 : 0 ≤ num := by unfold num; positivity
    change 0 ≤ num / ((D.R.n : ℝ) * rankBudget D.R L.sc.x L.sc.eps) ∧
      num / ((D.R.n : ℝ) * rankBudget D.R L.sc.x L.sc.eps) ≤ L.sc.b ^ 4
    refine ⟨div_nonneg hn0 (zero_le_one.trans hd), (div_le_self hn0 hd).trans ?_⟩
    unfold num
    calc
      _ ≤ L.sc.b * L.sc.b * L.sc.b * L.sc.b := by gcongr
      _ = _ := by ring
  exact ⟨add_nonneg hB.1 hN.1,by linarith only [hB.2,hN.2]⟩

private theorem entropy_le {y z b : ℝ} (hb : 1 ≤ b) (hy : 0 ≤ y)
    (hyb : y ≤ 2 * b ^ 2) (hz : |z| ≤ 7 * b) :
    phF y - y * z ≤ 18 * b ^ 4 := by
  have hlog : Real.log y ≤ y := by
    rcases hy.eq_or_lt with h|h
    · rw [← h, Real.log_zero]
    · linarith only [Real.log_le_sub_one_of_pos h]
  have hb2 : b ≤ b ^ 2 := le_self_pow₀ hb (by norm_num)
  have hsum : Real.log y - z ≤ 9 * b ^ 2 := by
    linarith only [hlog,hyb,hb2,hz,neg_le_abs z]
  unfold phF
  calc
    _ ≤ y * (Real.log y - z) := by linarith only [hy]
    _ ≤ (2 * b ^ 2) * (9 * b ^ 2) :=
      (mul_le_mul_of_nonneg_left hsum hy).trans (mul_le_mul_of_nonneg_right hyb (by positivity))
    _ = _ := by ring

/-- Le terme log T est de signe favorable dans ce sens de comparaison. -/
private theorem main_price (hs : SizesAt L) (hp : szPol L ≤ L.sc.b)
    (u : D.what₂.Word) : L.MAIN u ≤ 18 * L.sc.b ^ 6 := by
  have hk := hs.2.2.1
  have hq := hs.2.2.2.2.2.2.1
  have htt := (TT_le hs.2.2.2.2.2.2.2.1).trans hp
  have hd := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl := (logOm_abs hq hd).trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hb := one_le_b L
  have hb0 := zero_le_one.trans hb
  have hm := (m_le L).trans hp
  have hterm (t : D.host.TT) :
      (D.R.m : ℝ) * (phF (L.aT t) - (L.aT t : ℝ) * L.logOm) -
        (L.aT t : ℝ) * Real.log ((D.mem u).A.T : ℝ) ≤ 18 * L.sc.b ^ 5 := by
    obtain ⟨ha,ha'⟩ := aT_bounds hk t
    have hat : (L.aT t : ℝ) ≤ 2 * L.sc.b ^ 2 := by
      rw [sq]
      exact ha'.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hb0) (by norm_num))
    have ht := entropy_le hb ha hat hl
    refine le_trans (sub_le_self _ (mul_nonneg ha (Real.log_natCast_nonneg _))) ?_
    calc
      _ ≤ L.sc.b * (18 * L.sc.b ^ 4) :=
        (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hm (by positivity))
      _ = _ := by ring
  unfold SizeData₂.MAIN
  refine (Finset.sum_le_sum (fun t _ => hterm t)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  calc
    _ ≤ L.sc.b * (18 * L.sc.b ^ 5) := mul_le_mul_of_nonneg_right htt (by positivity)
    _ = _ := by ring
private theorem scale_price_bound (hs : SizesAt L) (hp : szPol L ≤ L.sc.b)
    {C e κ : ℝ} (hb : 26 ≤ L.sc.b) (hc : C ≤ L.sc.b)
    (he : L.sc.x ^ (e * L.sc.eps) ≤ L.sc.b)
    (hfo : L.Fo ≤ L.sc.b ^ 2)
    (u : D.what₂.Word) (hd : -(D.div.h u + κ) ≤ L.sc.b ^ 2) :
    limitAt L C e u - κ ≤ L.sc.b ^ 8 := by
  have hb1 := one_le_b L
  have hb0 := zero_le_one.trans hb1
  have hmain := main_price hs hp u
  have htt := (TT_le hs.2.2.2.2.2.2.2.1).trans hp
  have hla := La_bounds hs.1 hs.2.2.1 hs.2.2.2.2.2.2.1
  have hla' := hla.2.trans (mul_le_mul_of_nonneg_left hp (by norm_num))
  have ha := (a_le L hs.2.2.1).trans (mul_le_mul_of_nonneg_right hp hb0)
  have hc1 : C * D.host.TT.card * L.sc.a * L.La ≤ 4 * L.sc.b ^ 5 := by
    calc
      _ ≤ L.sc.b * L.sc.b * (L.sc.b * L.sc.b) * (4 * L.sc.b) :=
          mul_le_mul (mul_le_mul (mul_le_mul hc htt (Nat.cast_nonneg _) hb0)
            ha (a_nonneg L) (by positivity)) hla' hla.1 (by positivity)
      _ = _ := by ring
  obtain ⟨hl,hu⟩ := rank_budgets hs.1 hp
  have hm := (m_le L).trans hp
  have hc2 : C * D.R.m * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps) ≤ 2 * L.sc.b ^ 7 := by
    calc
      _ ≤ L.sc.b * L.sc.b * (2 * L.sc.b ^ 4) * L.sc.b :=
        mul_le_mul (mul_le_mul (mul_le_mul hc hm (Nat.cast_nonneg _) hb0)
          hu hl (by positivity)) he (Real.rpow_nonneg (sc_x_pos L).le _) (by positivity)
      _ = _ := by ring
  have hp2 : L.sc.b ^ 2 ≤ L.sc.b ^ 7 := pow_le_pow_right₀ hb1 (by norm_num)
  have hp5 : L.sc.b ^ 5 ≤ L.sc.b ^ 7 := pow_le_pow_right₀ hb1 (by norm_num)
  have hp6 : L.sc.b ^ 6 ≤ L.sc.b ^ 7 := pow_le_pow_right₀ hb1 (by norm_num)
  have hz : 26 * L.sc.b ^ 7 ≤ L.sc.b ^ 8 := by
    calc
      _ ≤ L.sc.b * L.sc.b ^ 7 := mul_le_mul_of_nonneg_right hb (by positivity)
      _ = _ := by ring
  unfold limitAt
  linarith only [hmain,hc1,hc2,hd,hfo,hp2,hp5,hp6,hz]

/-- Le seuil peut dépendre de la famille et des deux constantes, jamais du mot
ou de l'indice. Aucune hypothèse de signe sur C ou e n'intervient. -/
theorem limit_by_scale (Fm : FamP eps) (ht : TuSize Fm) (C e : ℝ) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∀ j,
      limitAt (Fm.L x i) C e j - kappaAt Fm x i ≤ (Fm.L x i).sc.b ^ 8 := by
  let E := scalePower Fm.Ct
  obtain ⟨t,h⟩ := power_by_scale Fm (max E (e*eps))
  obtain ⟨s,hg⟩ := gauges_of_family Fm
  obtain ⟨r,hr⟩ := hExpl6_lower_pow Fm ht
  refine ⟨max (max t s) (max r (max 26 C)),fun x hx i j => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨htx,hsx⟩,hrx,h26,hC⟩ := hx
  obtain ⟨hxf,hh⟩ := h x htx
  have hx1 : 1 ≤ x := by linarith only [h26]
  have hsc := Fm.L_x x i hxf
  have hs := Fm.sizes x hxf i
  have hx9 : 9 ≤ (Fm.L x i).sc.x := by rw [hsc]; linarith only [h26]
  have hpow {a : ℝ} (ha : a ≤ max E (e * eps)) : x ^ a ≤ (Fm.L x i).sc.b :=
    (Real.rpow_le_rpow_of_exponent_le hx1 ha).trans (hh i)
  have h5 : 5 ≤ max Fm.Ct 5 := le_max_right _ _
  have hxE : 1 ≤ E := by unfold E scalePower; linarith only [h5]
  have hjE : max Fm.Ct 5 + 3 ≤ E := by unfold E scalePower; linarith only [h5]
  have hxb : x ≤ (Fm.L x i).sc.b := by
    simpa only [Real.rpow_one] using hpow (hxE.trans (le_max_left _ _))
  have hp := szPol_le_rpow hs hx9
  rw [hsc,Fm.Ct_eq] at hp
  have hp' := hp.trans (hpow (hjE.trans (le_max_left _ _)))
  have he : (Fm.L x i).sc.x ^ (e * (Fm.L x i).sc.eps) ≤ (Fm.L x i).sc.b := by
    rw [hsc, Fm.L_eps]
    exact hpow (le_max_right _ _)
  have hxB : x ^ E * (Fm.L x i).sc.b ≤ (Fm.L x i).sc.b ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hpow (le_max_left _ _)) (Real.exp_pos _).le
  have hfo := ((hg x hsx hxf i).2).trans hxB
  have hd := hr x hrx hxf i j
  rw [← Fm.h_eq x hxf i j] at hd
  exact scale_price_bound hs hp' (h26.trans hxb) (hC.trans hxb) he hfo j (hd.trans hxB)

#print axioms t2_budget
#print axioms rank_budgets
#print axioms entropy_le
#print axioms main_price
#print axioms scale_price_bound
#print axioms limit_by_scale
end Cyrilumi.Cotes.Representations
end


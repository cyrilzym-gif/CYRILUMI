import CyrilumiQuotientHN

/-!
CYRILUMI · 25 décembre 2026 · Portée du seuil de compensation
Cyril Szymanski avec ChatGPT et Codex.

Données et notations de la preuve longue d'Alpöge et Claude, version ab0b7522.
Le calcul des exposants suit hhRest_of_parts dans HeightBoundOfComponentBounds
et SharpFunctions.FunTop. La borne du terme de rang utilise directement
SizeN et SizeM, définis dans ElevenLe.

Pour c = T₀ - κ et d = H - c, on veut q★ - R ≤ d. Le mot choisi
fournit une borne supérieure pour q★. La grille de base fixe T₀.
Aucune majoration de la pente maximale du réseau de lignes n'est requise.

Dans les lemmes, q désigne le plancher renforcé q★. Ce plancher,
les deux premières estimations, la minoration de
hauteur et les identifications arithmétiques de la base restent à établir
pour la famille considérée. La comparaison spectrale après recentrage
est une étape distincte.
-/

open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Cyrilumi.QuotientHN

noncomputable section
namespace Cyrilumi.Portee

/-- Une seule somme signée suffit. Cette version ne demande que les
inégalités de pente au mot considéré. -/
theorem signed_sum {D : D7} {L : SizeData₂ D} (u : D.what₂.Word)
    {q H c R C : ℝ}
    (floor_u : q ≤ (D.div.Nu u).mu - D.div.h u)
    (mu : (D.div.Nu u).mu ≤ (D.div.Nu u).muMax)
    (slope : (D.div.Nu u).muMax ≤ ((D.fm u).lat 0).muMax +
      L.Ga + L.Fo - L.Ee u + C * D.R.m * L.B0)
    (budget : ((D.fm u).lat 0).muMax + L.Ga + L.Fo - L.Ee u +
      C * D.R.m * L.B0 - D.div.h u + c ≤ R + H) :
    q - R ≤ H - c := by
  linarith only [floor_u, mu, slope, budget]

/-- Spécialisation aux quatre composantes de CYRILUMI. Dans Lat_at,
word_from_parts utilise uniquement la comparaison des pentes du mot. -/
theorem via_fourParts {D : D7} {L : SizeData₂ D} (u : D.what₂.Word)
    {q H T κ W R C : ℝ}
    (floor_u : q ≤ (D.div.Nu u).mu - D.div.h u)
    (hn : SlopesN_at L C) (hl : Lat_at D)
    (hp : fourParts D L C κ W u) (budget : 4 * W + T ≤ R + H) :
    q - R ≤ H - (T - κ) := by
  linarith only [floor_u, word_from_parts u hn hl hp, budget]

/-- Coût de rang. Les bornes de taille donnent m ≤ x, f ≤ x⁴ et
L ≤ x. On peut donc utiliser l'exposant 8 indépendamment de Ct. -/
theorem rank_cost {D : D7} {L : SizeData₂ D} {C : ℝ}
    (hn : SizeN L) (hm : SizeM L) (hx : 2 ≤ L.sc.x) (hc : C ≤ L.sc.x) :
    C * D.R.m * L.B0 ≤ L.sc.x ^ (8 : ℝ) * L.sc.b := by
  have hx1 : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
  have hx0 : 0 < L.sc.x := lt_of_lt_of_le one_pos hx1
  have hb : 0 < L.sc.b := Real.exp_pos L.sc.L
  have hL0 : 0 < L.sc.L := Real.rpow_pos_of_pos hx0 L.sc.eps
  have hL : L.sc.L ≤ L.sc.x := by
    calc L.sc.L ≤ L.sc.x ^ (1 : ℝ) :=
           Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [L.sc.eps_lt] : L.sc.eps ≤ 1)
         _ = L.sc.x := Real.rpow_one _
  have hd : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith only [L.sc.eps_pos])
  have hs : Real.sqrt (L.sc.x * L.sc.delta1) ≤ L.sc.x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hx0.le hd)
  have hm' : (D.R.m : ℝ) ≤ L.sc.x := by
    calc (D.R.m : ℝ) ≤ L.sc.x ^ szTh L * L.sc.x ^ (1 / 2 : ℝ) :=
           hm.2.trans (mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hx0 _).le)
         _ = L.sc.x ^ (szTh L + 1 / 2) := (Real.rpow_add hx0 _ _).symm
         _ ≤ L.sc.x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1
           (by unfold szTh; linarith only [L.sc.eps_lt])
         _ = L.sc.x := Real.rpow_one _
  have hn' : (D.R.n : ℝ) ≤ L.sc.x ^ (3 : ℝ) :=
    hn.2.trans (Real.rpow_le_rpow_of_exponent_le hx1
      (by unfold szTh; linarith only [L.sc.eps_lt]))
  have hf : (D.R.f : ℝ) ≤ L.sc.x ^ (4 : ℕ) := by
    calc (D.R.f : ℝ) = 2 * (D.R.n : ℝ) := by unfold Ranks.f; push_cast; ring
         _ ≤ L.sc.x * L.sc.x ^ (3 : ℝ) := mul_le_mul hx hn' (Nat.cast_nonneg _) hx0.le
         _ = L.sc.x ^ (4 : ℕ) := by
           rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
           ring
  have hB : L.B0 = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L := rfl
  have hB' : L.B0 ≤ L.sc.x ^ (4 : ℕ) * L.sc.x * L.sc.b * L.sc.x := by
    rw [hB]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul hf hm' (Nat.cast_nonneg _) (by positivity)) hb.le)
      hL hL0.le (by positivity)
  have hB0 : 0 ≤ L.B0 := by rw [hB]; positivity
  calc C * D.R.m * L.B0 ≤ L.sc.x * L.sc.x * (L.sc.x ^ (4 : ℕ) * L.sc.x * L.sc.b * L.sc.x) :=
         mul_le_mul (mul_le_mul hc hm' (Nat.cast_nonneg _) hx0.le) hB' hB0 (by positivity)
       _ = L.sc.x ^ (8 : ℝ) * L.sc.b := by
         rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
         ring

/-- Pour x ≥ 5, un seul degré supplémentaire couvre cinq contributions. -/
theorem five {x b E CH : ℝ} (hx : 5 ≤ x) (hb : 0 ≤ b) (he : E + 1 ≤ CH) :
    5 * (x ^ E * b) ≤ x ^ CH * b := by
  have hx0 : 0 < x := by linarith
  calc 5 * (x ^ E * b) ≤ x * (x ^ E * b) :=
         mul_le_mul_of_nonneg_right hx (by positivity)
       _ = x ^ (E + 1) * b := by rw [Real.rpow_add hx0, Real.rpow_one]; ring
       _ ≤ x ^ CH * b := mul_le_mul_of_nonneg_right
         (Real.rpow_le_rpow_of_exponent_le (by linarith) he) hb

/-- Exposant commun. A est l'exposant intérieur de la grille,
max A 1 + 1 celui de FunTop, et la dernière entrée est EdHH. -/
def exponent (Eb Ec A Ct : ℝ) : ℝ :=
  max (max Eb Ec) (max (max A 1 + 1) (9 * (max Ct 5 + 3) + 1))

/-- Portée au niveau d'un translaté. Le mot u peut être le mot distingué
du dossier. La dernière hypothèse a la forme de hExpl6_lower_pow. -/
theorem at_word {eps : ℝ} (Fm : FamP eps) {x : ℝ} (hx1 : Fm.x1 < x)
    (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word)
    {C q H Eb Ec A CH : ℝ}
    (hx : 5 ≤ x) (hc : C ≤ x) (hh : 0 ≤ H)
    (he : exponent Eb Ec A Fm.Ct + 1 ≤ CH)
    (hn : SlopesN_at (Fm.L x i) C) (hl : Lat_at (Fm.D x i))
    (floor_u : q ≤ ((Fm.D x i).div.Nu u).mu - (Fm.D x i).div.h u)
    (hb : (((Fm.D x i).fm u).lat 0).muMax ≤ x ^ Eb * (Fm.L x i).sc.b)
    (hg : (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u ≤ x ^ Ec * (Fm.L x i).sc.b)
    (hd : -(DV.hExpl6 (Fm.D x i) (Fm.L x i) (Fm.X x i) Fm.Csz u +
        DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))) ≤
      x ^ (9 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b) :
    q - x ^ CH * (Fm.L x i).sc.b ≤
      H - (x ^ A * (Fm.L x i).sc.b -
        DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))) := by
  let E := exponent Eb Ec A Fm.Ct
  have hB : 0 ≤ (Fm.L x i).sc.b := (Real.exp_pos (Fm.L x i).sc.L).le
  have rp (a : ℝ) (ha : a ≤ E) : x ^ a * (Fm.L x i).sc.b ≤ x ^ E * (Fm.L x i).sc.b :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx]) ha) hB
  have hbE : Eb ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcE : Ec ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have haE : max A 1 + 1 ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdE : 9 * (max Fm.Ct 5 + 3) + 1 ≤ E :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have h8 : 8 ≤ E := by linarith only [hdE, le_max_right Fm.Ct (5 : ℝ)]
  have ha : A ≤ E := by linarith only [haE, le_max_left A (1 : ℝ)]
  have hsc : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  have sizes := Fm.sizes x hx1 i
  have hr := rank_cost (C := C) sizes.1 sizes.2.1
    (by rw [hsc]; linarith only [hx]) (by rw [hsc]; exact hc)
  rw [hsc] at hr
  refine via_fourParts u (W := x ^ E * (Fm.L x i).sc.b) floor_u hn hl ?_ ?_
  · refine ⟨hb.trans (rp _ hbE), hg.trans (rp _ hcE), hr.trans (rp _ h8), ?_⟩
    rw [Fm.h_eq x hx1 i u]
    linarith only [hd.trans (rp _ hdE)]
  · have h5 : 5 * (x ^ E * (Fm.L x i).sc.b) ≤ x ^ CH * (Fm.L x i).sc.b := five hx hB he
    linarith only [h5, rp A ha, hh]

/-- Le même seuil T - κ est admissible dans la comparaison de H1
si l'on dispose des bornes de base et de la clause Qb de division. -/
theorem base_limit {T κ μ₀ B Λ Q : ℝ}
    (hμ : -μ₀ - κ ≤ B) (hQ : B + T + 28 * Λ ≤ Q) (hΛ : 0 ≤ Λ) :
    T - κ - μ₀ ≤ Q := by
  linarith only [hμ, hQ, hΛ]

#print axioms signed_sum
#print axioms via_fourParts
#print axioms rank_cost
#print axioms five
#print axioms at_word
#print axioms base_limit

end Cyrilumi.Portee
end

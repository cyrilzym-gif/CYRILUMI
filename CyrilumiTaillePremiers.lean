import PassageRepresentations

/-!
CYRILUMI · Taille des deux premiers et réserve du transport
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.

Les notions de rang et de taille proviennent de la formalisation Alpöge
et Claude, leanprover-community/riemann-hypothesis, révision ab0b7522.
Références dans src

* Formalism/SharpRestriction/ElevenLe.lean, lignes 123–138, SizeG et SizesAt.
* Formalism/SharpRestriction/ParConsts.lean, ligne 44, FamP.sizes.
* Development/AbelianVarietyTheory/Proofs/DivisorProofs/
  FourFRLeMinGOfSizeG.lean, lignes 8–44, comparaison des rangs.
* Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean,
  lignes 280–324, QOfR_le_record et hg_of_sizeG.

On conserve le facteur k^8 de SizeG. La comparaison passe alors par
48 Q ≤ k^6 b^8. Le majorant 3 b^8 suffit pour tous les rangs considérés.
Le calcul s'applique aux premiers déjà fixés par D. Il reste à borner la
réserve effective de chaque point ou à vérifier les trois bornes séparées
du dernier lemme. Aucune hypothèse LinkDIV ou fun0 n'intervient ici.
-/

open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.PrimeDegreeVariant (LevelRatioBound frg)
open Formalism.L2.Indef Cyrilumi.QuotientHN

noncomputable section
namespace Cyrilumi.Cotes.Representations

variable {D : D7} {L : SizeData₂ D} {q Q : ℝ} {eps : ℝ}

/-- Le coefficient est positif ou nul même si Q n'a pas de signe imposé. -/
theorem prime_budget_scaled (hG : SizeG L)
    (hQ : 48 * Q ≤ (D.R.k : ℝ) ^ 6 * L.sc.b ^ 8) :
    24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  have hf : (D.R.f : ℝ) ≤ D.R.k := by
    have hf' : D.R.f ≤ D.R.k := by
      unfold Ranks.f Ranks.n
      exact D.R.f_le_k
    exact_mod_cast hf'
  have hr : (D.R.r : ℝ) ≤ 2 * (D.R.k : ℝ) := by
    have hr' : D.R.r ≤ 2 * D.R.k := by
      have hm := D.R.m_add_three_le_k
      unfold Ranks.r
      omega
    exact_mod_cast hr'
  have hfr : 24 * (D.R.f : ℝ) * D.R.r ≤ 24 * (D.R.k : ℝ) * (2 * (D.R.k : ℝ)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) hr
      (Nat.cast_nonneg _) (by positivity)
  have htop : Q ≤ (D.R.k : ℝ) ^ 6 * L.sc.b ^ 8 / 48 := by linarith only [hQ]
  have hscale : 24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := by
    calc
      _ ≤ 24 * (D.R.f : ℝ) * D.R.r * ((D.R.k : ℝ) ^ 6 * L.sc.b ^ 8 / 48) :=
        mul_le_mul_of_nonneg_left htop (by positivity)
      _ ≤ 24 * (D.R.k : ℝ) * (2 * (D.R.k : ℝ)) * ((D.R.k : ℝ) ^ 6 * L.sc.b ^ 8 / 48) :=
        mul_le_mul_of_nonneg_right hfr (by positivity)
      _ = ((D.R.k : ℝ) * L.sc.b) ^ 8 := by ring
  rw [Nat.cast_min]
  exact le_min (hscale.trans (hG 0 0).1) (hscale.trans (hG 1 1).1)

/-- La borne uniforme utilise seulement 144 ≤ k^6 et b^8 ≥ 0. -/
theorem prime_budget_of_sizeG (hG : SizeG L) (hQ : Q ≤ 3 * L.sc.b ^ 8) :
    24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  have hk : (5 : ℝ) ≤ D.R.k := by
    have hm := D.R.two_le_m
    have hkm := D.R.m_add_three_le_k
    exact_mod_cast (show 5 ≤ D.R.k by omega)
  have hk6 : (144 : ℝ) ≤ (D.R.k : ℝ) ^ 6 :=
    (by norm_num : (144 : ℝ) ≤ 5 ^ 6).trans (pow_le_pow_left₀ (by norm_num) hk 6)
  apply prime_budget_scaled hG
  calc
    48 * Q ≤ 48 * (3 * L.sc.b ^ 8) := mul_le_mul_of_nonneg_left hQ (by norm_num)
    _ = 144 * L.sc.b ^ 8 := by ring
    _ ≤ (D.R.k : ℝ) ^ 6 * L.sc.b ^ 8 :=
      mul_le_mul_of_nonneg_right hk6 (by positivity)

theorem sizeG_of_family (Fm : FamP eps) {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x) :
    SizeG (Fm.L x i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hG, -⟩ :=
    Fm.sizes x hx i
  exact hG

theorem prime_budget_of_family (Fm : FamP eps) {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x)
    (hQ : Q ≤ 3 * (Fm.L x i).sc.b ^ 8) :
    24 * ((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.r * Q ≤
      ((min ((Fm.D x i).host.g 0) ((Fm.D x i).host.g 1) : ℕ) : ℝ) :=
  prime_budget_of_sizeG (sizeG_of_family Fm hx i) hQ

/-- La même estimation fournit le niveau requis pour les multiplicités
et la borne de transport pour toute réserve q comprise entre 1 et Q. -/
theorem scale_and_levels_of_family (Fm : FamP eps) {x : ℝ} (hx : Fm.x1 < x) (i : Fm.Ix x)
    (hq : 1 ≤ q) (hroom : q ≤ Q) (hQ : Q ≤ 3 * (Fm.L x i).sc.b ^ 8) :
    LevelRatioBound (Fm.D x i) ∧ 0 ≤ 8 * frg (Fm.D x i) ∧
      3 * (8 * frg (Fm.D x i)) * q ≤ 1 := by
  obtain ⟨hlev,hd,hδ⟩ := scale_and_levels (Fm.D x i) (hq.trans hroom)
    (prime_budget_of_family Fm hx i hQ)
  exact ⟨hlev, hd, (mul_le_mul_of_nonneg_left hroom (mul_nonneg (by norm_num) hd)).trans hδ⟩

/-- Le terme de normalisation s'annule dans la somme. On fournit directement
la borne sur les premiers avec Q égal à la réserve de la base. -/
theorem prime_budget_of_reserve {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    {P : IndefSide Df N} (b : BasePlaces P) (hG : SizeG L) {T₀ Λ : ℝ}
    (hB : b.ceiling - kMean P.κ ≤ L.sc.b ^ 8)
    (hT : T₀ ≤ L.sc.b ^ 8) (hΛ : 28 * Λ ≤ L.sc.b ^ 8) :
    24 * (D.R.f : ℝ) * D.R.r * reserveFor b (T₀ - kMean P.κ) Λ ≤
      ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  have hb : (1 : ℝ) ≤ L.sc.b := by
    unfold Scale.b Scale.L
    exact Real.one_le_exp (Real.rpow_nonneg (le_trans zero_le_one L.sc.one_lt_alt.le) _)
  have hb8 : 1 ≤ L.sc.b ^ 8 := one_le_pow₀ hb
  apply prime_budget_of_sizeG hG
  unfold reserveFor
  exact max_le (by linarith only [hb8]) (by linarith only [hB, hT, hΛ])

#print axioms prime_budget_scaled
#print axioms prime_budget_of_sizeG
#print axioms sizeG_of_family
#print axioms prime_budget_of_family
#print axioms scale_and_levels_of_family
#print axioms prime_budget_of_reserve

end Cyrilumi.Cotes.Representations
end

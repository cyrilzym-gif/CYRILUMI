import Formalism.HarderNarasimhan.HarderNarasimhanProofs.FrameHermSharpB
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.DualPl
import Formalism.SharpRestriction.GlobalSchurBounds.TopDensityNGeSixteen

/-!
CYRILUMI · 25 décembre 2026 · Quotient du réseau cible
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Dépendances publiques du développement Alpöge–Claude, Lean 4.33.1.
La preuve ne requiert aucun import privé de CYRILUMI.
La réduction identifie un coût à estimer. Elle ne majore pas ce coût
pour toutes les données D7.
-/

open Finset Formalism.HN Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.Lnk
open Formalism.LFunctionChainParameters.MatrixLatticeEstimates
open Module NumberField

noncomputable section
namespace Cyrilumi.QuotientHN

def overflowMean {n : ℕ} (x : Fin n → ℝ) (s H : ℝ) : ℝ :=
  (∑ j, max (s - H - x j) 0) / (n : ℝ)

theorem over_zero {n : ℕ} (x : Fin n → ℝ) (s H : ℝ)
    (hx : ∀ j, s - H ≤ x j) : overflowMean x s H = 0 := by
  unfold overflowMean
  have hh : ∀ j, max (s - H - x j) 0 = 0 := fun j => max_eq_right (sub_nonpos.mpr (hx j))
  simp [hh]

def targetOver {K W κ : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] [AddCommGroup W]
    [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W] [Fintype κ] [DecidableEq κ]
    (b' : Basis κ K W) (X' : InfinitePlace K → Matrix κ κ ℂ) (cc : Submodule (𝓞 K) W)
    (s H : ℝ) : ℝ :=
  overflowMean (fun j => 2 * slopeList (Formalism.HermitianLatticesTheory.realize b' X') cc j
    + slopeNormalisingConstant K) s H

def overD (D : D7) (q U H : ℝ) : ℝ :=
  targetOver D.div.RR.dualB D.div.RR.dualX D.div.RR.dualL (q+U) H

/-- Les pentes atteignant le seuil forment un segment initial,
y compris lorsque plusieurs pentes coïncident au seuil. -/
private theorem before_cut {n k : ℕ} (x : Fin n → ℝ) (a : ℝ)
    (hx : Antitone x) (hk : (univ.filter (fun j => a ≤ x j)).card = k)
    (j : Fin n) : j.val < k ↔ a ≤ x j := by
  constructor
  · intro hj
    by_contra h
    have sub : univ.filter (fun i => a ≤ x i) ⊆
        univ.filter (fun i : Fin n => i.val < j.val) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! hji
      exact h (le_trans (mem_filter.mp hi).2 (hx (show j ≤ i from hji)))
    have hh := card_le_card sub
    rw [hk, card_filter_val_lt_alt n j.val j.isLt.le] at hh
    exact (not_le_of_gt hj) hh
  · intro hj
    have sub : univ.filter (fun i : Fin n => i.val < j.val + 1) ⊆
        univ.filter (fun i => a ≤ x i) := by
      intro i hi
      have hij : i.val ≤ j.val := Nat.le_of_lt_succ (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, le_trans hj (hx (show i ≤ j from hij))⟩
    have hh := card_le_card sub
    rw [hk, card_filter_val_lt_alt n (j.val + 1) j.isLt] at hh
    exact hh

private theorem low_sum {n k : ℕ} (x : Fin n → ℝ) (a : ℝ)
    (hx : Antitone x) (hk : (univ.filter (fun j => a ≤ x j)).card = k) :
    (∑ j, max (a - x j) 0) = a * (n : ℝ) - (∑ j, x j) +
      ((∑ j, if j.val < k then x j else 0) - a * (k : ℝ)) := by
  have hkn : k ≤ n := by
    rw [← hk]
    simpa using (card_filter_le (univ : Finset (Fin n)) (fun j => a ≤ x j))
  rw [sum_ite_val_lt_sub_mul n k hkn x a]
  have hbase : a * (n : ℝ) - (∑ j, x j) = ∑ j, (a - x j) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [hbase, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < k
  · have h := (before_cut x a hx hk j).mp hj
    rw [if_pos hj, max_eq_right (sub_nonpos.mpr h)]
    ring
  · have h := le_of_not_ge (mt (before_cut x a hx hk j).mpr hj)
    rw [if_neg hj, max_eq_left (sub_nonneg.mpr h), add_zero]

/-- Le quotient est pris avec la métrique quotient de la réalisation réelle.
Le dénominateur est le rang du réseau entier, même si le quotient est nul. -/
def quotientExcess {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (a : ℝ) : ℝ :=
  let Q := Formalism.F.quot (zl ρ L) (zl ρ (hnStep ρ L a))
  2 * (a * (Formalism.F.rk Q : ℝ) - Formalism.F.deg Q) / (rk ρ L : ℝ)

theorem low_sum_eq_quotient {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (a : ℝ) :
    (∑ j, max (a - slopeList ρ L j) 0) =
      let Q := Formalism.F.quot (zl ρ L) (zl ρ (hnStep ρ L a))
      a * (Formalism.F.rk Q : ℝ) - Formalism.F.deg Q := by
  let T := hnStep ρ L a
  let Q := Formalism.F.quot (zl ρ L) (zl ρ T)
  obtain ⟨hmono, hcard, hsum, _, hpoly⟩ := polygon_slopes_characterization R V E ρ L hL
  have hs : IsSat ρ L T := (frameB_hnStep R V E ρ L hL a).1
  obtain ⟨_, hr, hd⟩ := Formalism.F.degQuot E (zl ρ L) (zl ρ T) hL.2 hs.2
  have hr' : (rk ρ L : ℝ) = (rk ρ T : ℝ) + (Formalism.F.rk Q : ℝ) := by
    exact_mod_cast (show rk ρ L = rk ρ T + Formalism.F.rk Q from hr)
  have hd' : deg ρ L = deg ρ T + Formalism.F.deg Q := hd
  rw [low_sum _ _ hmono (hcard a), hsum]
  change a * (rk ρ L : ℝ) - deg ρ L + (hnPoly ρ L (rk ρ T) - a * (rk ρ T : ℝ)) =
    a * (Formalism.F.rk Q : ℝ) - Formalism.F.deg Q
  have he : deg ρ T = hnPoly ρ L (rk ρ T) := hpoly a
  rw [← he, hd']
  linear_combination a * hr'

/-- Passage des pentes réelles aux pentes normalisées. -/
theorem overflow_eq_quotient {R V E : Type} [Ring R] [AddCommGroup V] [Module R V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (s g : ℝ) :
    overflowMean (fun j => 2 * slopeList ρ L j + g) s 0 =
      quotientExcess ρ L ((s - g) / 2) := by
  have hs (x : ℝ) : max (s - 0 - (2 * x + g)) 0 = 2 * max ((s - g) / 2 - x) 0 := by
    by_cases h : x ≤ (s - g) / 2
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (by linarith : 0 ≤ s - 0 - (2 * x + g))]
      ring
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),
        max_eq_right (by linarith : s - 0 - (2 * x + g) ≤ 0), mul_zero]
  unfold overflowMean
  simp only [hs, ← Finset.mul_sum]
  rw [low_sum_eq_quotient ρ L hL]
  rfl

/-- Coût du quotient canonique pour la cible duale du dossier D7. -/
def quotientCost (D : D7) (κ W : ℝ) : ℝ :=
  quotientExcess (Formalism.HermitianLatticesTheory.realize D.div.RR.dualB D.div.RR.dualX)
    D.div.RR.dualL ((κ - W - slopeNormalisingConstant D.what₂.LL) / 2)

theorem overD_eq_quotientCost (D : D7) (κ W : ℝ) (hRR : D.RRFull) :
    overD D (κ - W) 0 0 = quotientCost D κ W := by
  have hX := DualPolygon.dualFrame_unit D.div.RR.X D.div_good.1
  have hL := (place_lattice_structure _ _ _ D.div.RR.dualB D.div.RR.dualX hX
    D.div.RR.dualL (cc_full D hRR).1).1
  unfold overD
  rw [add_zero]
  exact overflow_eq_quotient _ _ hL (κ - W) (slopeNormalisingConstant D.what₂.LL)

def fourParts (D : D7) (L : SizeData₂ D) (c κ W : ℝ) (i : D.what₂.Word) : Prop :=
  ((D.fm i).lat 0).muMax ≤ W ∧ L.Ga + L.Fo - L.Ee i ≤ W ∧
  c * D.R.m * L.B0 ≤ W ∧ - D.div.h i - κ ≤ W

theorem word_from_parts {D : D7} {L : SizeData₂ D} {c κ W : ℝ} (i : D.what₂.Word)
    (hn : SlopesN_at L c) (hl : Lat_at D) (hp : fourParts D L c κ W i) :
    (D.div.Nu i).mu - D.div.h i ≤ κ + 4*W := by
  obtain ⟨h1,h2,h3,h4⟩ := hp
  linarith only [(hl.1 i).2, (hn i).1, h1,h2,h3,h4]

theorem quotient_zero_of_fifth (D : D7) (κ W : ℝ) (hRR : D.RRFull)
    (hl : Lat_at D) (h5 : D.div.RR.muMax + κ ≤ W) :
    quotientCost D κ W = 0 := by
  rw [← overD_eq_quotientCost D κ W hRR]
  unfold overD targetOver
  apply over_zero
  intro j
  have hX := DualPolygon.dualFrame_unit D.div.RR.X D.div_good.1
  obtain ⟨hL, hr, _⟩ := place_lattice_structure _ _ _ D.div.RR.dualB D.div.RR.dualX hX
    D.div.RR.dualL (cc_full D hRR).1
  have hn : D.div.RR.dualL ≠ ⊥ := by
    intro he
    have hz : rkK D.div.RR.dualL = 0 := by rw [he]; simp [rkK]
    rw [hz,mul_zero] at hr
    exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j.val) j.isLt)) hr
  have hex := ((polygon_extreme_slopes _ _ _ _ _ hL hn).1 j).1
  have hmin := hl.2
  unfold HLat.muMinDual at hmin
  rw [frameB_muMinDef] at hmin
  linarith only [hex,hmin,h5]

#print axioms low_sum_eq_quotient
#print axioms overflow_eq_quotient
#print axioms overD_eq_quotientCost
#print axioms word_from_parts
#print axioms quotient_zero_of_fifth
end Cyrilumi.QuotientHN
end

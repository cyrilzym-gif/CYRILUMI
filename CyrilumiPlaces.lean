import Formalism.LocalRingCardinality.RankBoundMonotoneInDimension
import Formalism.QuotientMetricDivisors.Statement

/-!
CYRILUMI · 25 décembre 2026 · Les places finies dans la borne de base
Cyril Szymanski avec ChatGPT et Codex.

Données et arguments adaptés de la formalisation d'Alpöge et Claude
(leanprover-community/riemann-hypothesis, révision ab0b7522).
Les chemins suivants sont relatifs à src/Formalism.

* QuotientMetricDivisors/Statement, lignes 28–32, définit vw et lw.
  MirabolicMackeyTheory/StatementT, lignes 16–18, définit plc et ramw.
  Les deux abréviations locales reprennent exactement leurs expressions.
* MirabolicMackeyTheory/MirabolicMackeyProofs/RamBasic, lignes 19–42,
  fournit l'argument sur la caractéristique résiduelle et la factorisation.
  LocalRingCardinality/RankBoundMonotoneInDimension, lignes 1056–1072,
  fournit bridge_unit_rule_holds pour la valuation additive de D7.
* LocalToGlobal/Divisibility/SmallTies, lignes 20–79, donne la réindexation
  des relèvements et la formule de Fo. Ici les deux supports sont comparés
  par une identité de sommes finies applicable à toute équivalence.
* LocalToGlobal/IndefiniteForms/IndefUse, lignes 271–287, donne la forme
  de la borne de moyenne duale. Les deux autres majorations correspondent
  à LocalToGlobal/Divisibility/ConstantGeTwentyEight, lignes 85–89.

Le dernier lemme prend les trois estimations séparément. Il ne prouve
ni l'existence des données locales ni ces estimations dans une famille.
Il n'exige aucune borne de pente maximale et n'utilise aucun paquet de
division contenant fun0.
-/

open NumberField IsDedekindDomain Formalism.BasicNotions
open Formalism.DivisionValues (vw)

noncomputable section
namespace Cyrilumi.Places

section Ramification

variable {K : Type} [Field K] [NumberField K]

abbrev plc (y : HeightOneSpectrum (𝓞 K)) : ℕ := ringChar (𝓞 K ⧸ y.asIdeal)

abbrev ramw (y : HeightOneSpectrum (𝓞 K)) : ℤ := vw y ((plc y : ℕ) : K)

/-- La caractéristique du corps résiduel est un premier sous la place. -/
theorem prime_below (y : HeightOneSpectrum (𝓞 K)) :
    (plc y).Prime ∧ ((plc y : ℕ) : 𝓞 K) ∈ y.asIdeal := by
  constructor
  · haveI := y.isMaximal
    letI : Field (𝓞 K ⧸ y.asIdeal) := Ideal.Quotient.field _
    haveI : Finite (𝓞 K ⧸ y.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ y.ne_bot
    unfold plc
    exact (CharP.char_is_prime_or_zero (𝓞 K ⧸ y.asIdeal) (ringChar (𝓞 K ⧸ y.asIdeal))).resolve_right
      (CharP.char_ne_zero_of_finite (𝓞 K ⧸ y.asIdeal) _)
  · unfold plc
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact ringChar.Nat.cast_ringChar

/-- Pour un entier non nul, la valuation du système D7 coïncide avec
le coefficient de l'idéal premier dans le diviseur principal. -/
theorem vAdd_integer (y : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (ha : a ≠ 0) :
    vAdd y (a : K) = vw y (a : K) := by
  have hspan : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hc : vw y (a : K) = ((Associates.mk y.asIdeal).count
      (Associates.mk (Ideal.span {a} : Ideal (𝓞 K))).factors : ℤ) := by
    unfold vw
    rw [← FractionalIdeal.count_coe K y hspan, FractionalIdeal.coeIdeal_span_singleton]
  have hv : y.intValuation a = WithZero.exp (-(vw y (a : K))) := by
    rw [hc, IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg y ha]
  change -WithZero.log (y.valuation K (algebraMap (𝓞 K) K a)) = _
  rw [y.valuation_of_algebraMap, hv, WithZero.log_exp, neg_neg]

/-- Le facteur de ramification est le même dans les deux conventions. -/
theorem ramw_eq (y : HeightOneSpectrum (𝓞 K)) :
    ramw y = (eWL K y : ℤ) := by
  obtain ⟨hp, hy⟩ := prime_below y
  have ha : ((plc y : ℕ) : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hv : vAdd y ((plc y : ℕ) : K) = ramw y := by
    have hcast : (((plc y : ℕ) : 𝓞 K) : K) = ((plc y : ℕ) : K) := by simp
    have h := vAdd_integer y ((plc y : ℕ) : 𝓞 K) ha
    rw [hcast] at h
    exact h
  exact hv.symm.trans (bridge_unit_rule_holds K (plc y) y hp hy)

end Ramification

/-- Les supports peuvent différer. Il suffit que chaque fonction
s'annule hors de son support et que les valeurs se correspondent. -/
theorem sum_supported {α β : Type} (e : α ≃ β) (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ)
    (hf : ∀ a, a ∉ s → f a = 0) (hg : ∀ b, b ∉ t → g b = 0)
    (agree : ∀ a, f a = g (e a)) :
    ∑ b ∈ t, g b = ∑ a ∈ s, f a := by
  classical
  calc
    ∑ b ∈ t, g b = ∑ b ∈ t ∪ s.map e.toEmbedding, g b := by
      exact Finset.sum_subset Finset.subset_union_left (fun b _ hb => hg b hb)
    _ = ∑ b ∈ s.map e.toEmbedding, g b := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro b _ hb
      have ha : e.symm b ∉ s := fun h =>
        hb (Finset.mem_map.mpr ⟨e.symm b, h, by simp⟩)
      have h := agree (e.symm b)
      rw [e.apply_symm_apply, hf _ ha] at h
      exact h.symm
    _ = ∑ a ∈ s, f a := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun a _ => (agree a).symm

section Division

variable {D : D7} {J : Type} [Fintype J]

theorem sum_lifts (e : J ≃ Fin D.R.m) (f : ℕ → ℝ) :
    ∑ k ∈ SizeData₂.lifts D, f k = ∑ j : J, f ((e j).val + 1) := by
  rw [Equiv.sum_comp e (fun i : Fin D.R.m => f (i.val + 1)),
    Fin.sum_univ_eq_sum_range (fun i => f (i + 1)), Finset.range_eq_Ico, Finset.sum_Ico_add']
  unfold SizeData₂.lifts
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

variable (L : SizeData₂ D) (e : J ≃ Fin D.R.m)
    (Tw : Finset (HeightOneSpectrum (𝓞 D.what₂.LL)))
    (F : HeightOneSpectrum (𝓞 D.what₂.LL) → J → ℝ)
    (tie : ∀ y j, F y j = L.F ((e j).val + 1) (D.plEq.symm y))
    (outside : ∀ y, y ∉ Tw → ∀ j, F y j = 0)

include tie outside in
/-- Le coût fini de la formule de base est exactement Fo dans D7.
Seule la composante de Untwisted concernant F est nécessaire. -/
theorem two_sum_eq_Fo :
    2 * (∑ j, ∑ y ∈ Tw, Formalism.DivisionValues.lw y * ((ramw y : ℝ) * F y j)) =
      L.Fo := by
  unfold SizeData₂.Fo
  rw [sum_lifts (D := D) e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_supported D.plEq L.supp Tw
    (fun w => SizeData₂.sz w (L.F ((e j).val + 1) w))
    (fun y => 2 * (Formalism.DivisionValues.lw y * ((ramw y : ℝ) * F y j))) ?_ ?_ ?_
  · intro w hw
    rw [L.F_supp _ _ hw, SizeData₂.sz, mul_zero, mul_zero]
  · intro y hy
    rw [outside y hy j, mul_zero, mul_zero, mul_zero]
  · intro w
    have hl : SizeData₂.lwP w = Formalism.DivisionValues.lw (D.plEq w) := rfl
    rw [tie, D.plEq.symm_apply_apply, SizeData₂.sz, hl, D.ram_eq w,
      ramw_eq, Int.cast_natCast]
    ring

include tie outside in
/-- μ est la moyenne du dual de la base. Le résultat est la prémisse
base de Cyrilumi.Blocs.limit_of_record, avec le signe -κ. -/
theorem base_from_places (l₃ E₁ E₂ : J → ℝ) {μ κ LG E₃ El₃ w err : ℝ}
    (boundsMu : μ ≤ κ + (∑ j, l₃ j) +
      2 * (∑ j, ∑ y ∈ Tw, Formalism.DivisionValues.lw y * ((ramw y : ℝ) * F y j)) +
      LG + (∑ j, (E₁ j + E₂ j)) + E₃)
    (main : (∑ j, l₃ j) ≤ w + El₃)
    (errors : El₃ + LG + (∑ j, (E₁ j + E₂ j)) + E₃ ≤ err) :
    μ - κ ≤ w + L.Fo + err := by
  rw [two_sum_eq_Fo L e Tw F tie outside] at boundsMu
  linarith only [boundsMu, main, errors]

end Division

#print axioms prime_below
#print axioms vAdd_integer
#print axioms ramw_eq
#print axioms sum_supported
#print axioms sum_lifts
#print axioms two_sum_eq_Fo
#print axioms base_from_places

end Cyrilumi.Places
end

import CyrilumiIndice

/-!
CYRILUMI · Hauteur avec facteurs métriques libres
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.

Dans la formalisation d'Alpöge et Claude, leanprover-community/riemann-hypothesis
ab0b7522, les conditions LevelAmb.EmbAt, SandAt et Sizes de
Formalism/LocalToGlobal/GlobalTheory/DivPassage.lean, lignes 70–81, utilisent
les mêmes entiers pour les métriques et les inclusions. Les bornes de taille
seules ne les identifient pas aux cardinaux des sous-groupes.

On utilise seulement une majoration à la source et une minoration au but.
La preuve généralise Cyrilumi.Blocs.height_index. La contraction provient
dans l'application de Formalism.IndefR.LatticeTransfer.metric. Le cas
de la moyenne locale de RowGSurj.lean, lignes 159–166, ne paie qu'une fois
le cardinal du sous-groupe. L'existence des applications et les inclusions
entières restent à démontrer pour toute réalisation particulière.
-/

open NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.HermitianLatticesTheory (normAt)
open Formalism.IndefR.LatticeTransfer

noncomputable section
namespace Cyrilumi.Blocs

/-- Le multiplicateur de l'inclusion peut être inférieur au facteur
métrique du but. Le cardinal du sous-groupe intervient séparément. -/
theorem budget_of_sizes {N p q h r : ℕ}
    (hp : p ≤ N) (hq : q ≤ N) (hh : h ≤ N) (hr : r ≤ p) :
    ((r * h : ℕ) : ℝ)^2 * (q : ℝ) ≤ (p : ℝ) * (N : ℝ)^4 := by
  have ht : (r * h)^2 * q ≤ p * N^4 := by
    calc
      _ ≤ (p * h)^2 * q := by gcongr
      _ = p * (p * h^2 * q) := by ring
      _ ≤ p * (N * N^2 * N) := by gcongr
      _ = _ := by ring
  exact_mod_cast ht

variable {K V W Z : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z]
    {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)

/-- Le facteur p minore la norme au but et q majore celle à la source,
après passage aux carrés. Seul leur rapport intervient dans le coût. -/
theorem height_factors_pow (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (N a k : ℕ) (hN : 0 < N) (p q : InfinitePlace K → ℝ)
    (hp : ∀ v, 0 < p v) (hbudget : ∀ v, (a : ℝ)^2 * q v ≤ p v * (N : ℝ)^k)
    (hj : ∀ v x, normAt u U v (J x)^2 ≤ q v * normAt b X v x^2)
    (hi : ∀ v y, p v * normAt c Y v y^2 ≤ normAt u U v (I y)^2)
    (hf : ∀ x, I (f x) = (a : K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ (k : ℝ) * Real.log (N : ℝ) := by
  apply Cyrilumi.Passage.height_column b X c Y f (N : ℝ) (Nat.one_le_cast.mpr hN) k
  intro v
  apply opNormAt_sq_le b X c Y hX v (IsTotallyComplex.isComplex v) f ((N : ℝ)^k) (by positivity)
  intro x
  rw [← normAt_sq_eq_majAt, ← normAt_sq_eq_majAt]
  have hn : normAt u U v (Q (J x)) ≤ normAt u U v (J x) :=
    (PlaceOperatorNorms.normAt_map_le u U u U hU v Q (J x)).trans
      ((mul_le_mul_of_nonneg_right (hq v) (normAt_nonneg _ _ _ _)).trans (one_mul _).le)
  apply le_of_mul_le_mul_left _ (hp v)
  calc
    _ ≤ normAt u U v (I (f x))^2 := hi v (f x)
    _ = (a : ℝ)^2 * normAt u U v (Q (J x))^2 := by rw [hf, sq_nat]
    _ ≤ (a : ℝ)^2 * (q v * normAt b X v x^2) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (normAt_nonneg _ _ _ _) hn 2).trans (hj v x)) (sq_nonneg _)
    _ = ((a : ℝ)^2 * q v) * normAt b X v x^2 := (mul_assoc _ _ _).symm
    _ ≤ (p v * (N : ℝ)^k) * normAt b X v x^2 :=
      mul_le_mul_of_nonneg_right (hbudget v) (sq_nonneg _)
    _ = _ := mul_assoc _ _ _

theorem height_factors (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (N a : ℕ) (hN : 0 < N) (p q : InfinitePlace K → ℝ)
    (hp : ∀ v, 0 < p v) (hbudget : ∀ v, (a : ℝ)^2 * q v ≤ p v * (N : ℝ)^4)
    (hj : ∀ v x, normAt u U v (J x)^2 ≤ q v * normAt b X v x^2)
    (hi : ∀ v y, p v * normAt c Y v y^2 ≤ normAt u U v (I y)^2)
    (hf : ∀ x, I (f x) = (a : K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ 4 * Real.log (N : ℝ) := by
  simpa using height_factors_pow b X c Y u U hX hU J I Q f N a 4 hN p q hp hbudget hj hi hf hq

/-- Dans la voie par l'indice, integral_avg fournit le facteur |H| et
l'inclusion fournit r. On peut en particulier prendre r = p = A.h1 et
q = A.h0 sous les conditions de taille de LevelAmb. -/
theorem height_index_free {G : Type} [Group G] [Fintype G]
    (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (H : Subgroup G) (r p q : ℕ) (hp : 0 < p) (hr : r ≤ p)
    (hpG : p ≤ Fintype.card G) (hqG : q ≤ Fintype.card G)
    (hj : ∀ v x, normAt u U v (J x)^2 ≤ (q : ℝ) * normAt b X v x^2)
    (hi : ∀ v y, (p : ℝ) * normAt c Y v y^2 ≤ normAt u U v (I y)^2)
    (hf : ∀ x, I (f x) = ((r * Nat.card H : ℕ) : K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ 4 * Real.log (Fintype.card G : ℝ) := by
  have hh : Nat.card H ≤ Fintype.card G :=
    (Subgroup.card_le_card_group H).trans (Nat.card_eq_fintype_card).le
  exact height_factors b X c Y u U hX hU J I Q f (Fintype.card G) (r * Nat.card H)
    Fintype.card_pos (fun _ => p) (fun _ => q) (fun _ => Nat.cast_pos.mpr hp)
    (fun _ => budget_of_sizes hpG hqG hh hr) hj hi hf hq

/-- Si la moyenne agit directement sur les orbites, le coût tombe à
2 log N dès que a ≤ p et que les deux facteurs sont bornés par N. -/
theorem height_orbit_free (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (N a p q : ℕ) (hp : 0 < p) (ha : a ≤ p) (hpN : p ≤ N) (hqN : q ≤ N)
    (hj : ∀ v x, normAt u U v (J x)^2 ≤ (q : ℝ) * normAt b X v x^2)
    (hi : ∀ v y, (p : ℝ) * normAt c Y v y^2 ≤ normAt u U v (I y)^2)
    (hf : ∀ x, I (f x) = (a : K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ 2 * Real.log (N : ℝ) := by
  have h : a^2 * q ≤ p * N^2 := by
    calc
      _ ≤ p^2 * q := by gcongr
      _ = p * (p * q) := by ring
      _ ≤ p * (N * N) := by gcongr
      _ = _ := by ring
  have hb : (a : ℝ)^2 * (q : ℝ) ≤ (p : ℝ) * (N : ℝ)^2 := by exact_mod_cast h
  simpa using height_factors_pow b X c Y u U hX hU J I Q f N a 2 (hp.trans_le hpN)
    (fun _ => p) (fun _ => q) (fun _ => Nat.cast_pos.mpr hp) (fun _ => hb) hj hi hf hq

#print axioms budget_of_sizes
#print axioms height_factors_pow
#print axioms height_factors
#print axioms height_index_free
#print axioms height_orbit_free
end Cyrilumi.Blocs
end

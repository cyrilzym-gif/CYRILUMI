import CyrilumiCouvre

/-!
CYRILUMI · Des multiplicités par bloc au rang total
Cyril Szymanski avec ChatGPT et Codex. L'argument utilise les projecteurs
de TransferStatement et les lemmes Lat.pe_facts, Lat.tr_of_core et Lat.Tr.rank
de la formalisation Alpöge et Claude, version ab0b7522.
-/

open Finset NumberField Module
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer

noncomputable section
namespace Cyrilumi.Blocs

variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [FiniteDimensional K Z] [Group G] [Fintype G]
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

/-- La trace donne la somme des rangs dès que les projecteurs centraux
reconstituent le projecteur de niveau après composition. -/
theorem projected_rank_sum (hE : IdemE) (hP : IdemP)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) (hτ : IsGood τ)
    (hfix : epP H χ ρ ∘ₗ eGood τ ρ = epP H χ ρ) :
    finrank K (LinearMap.range (epP H χ ρ)) =
      ∑ s, finrank K (LinearMap.range (epP H χ ρ ∘ₗ eS (τ s) ρ)) := by
  obtain ⟨he, -⟩ := hE K G S T τ hτ Z ρ
  obtain ⟨hc, hp⟩ := hP K G Z ρ
  have hproj : IsIdempotentElem (epP H χ ρ) := (hp H χ).1
  have hblock (s : S) : IsIdempotentElem (epP H χ ρ ∘ₗ eS (τ s) ρ) := by
    change (epP H χ ρ ∘ₗ eS (τ s) ρ) ∘ₗ (epP H χ ρ ∘ₗ eS (τ s) ρ) =
      epP H χ ρ ∘ₗ eS (τ s) ρ
    exact LinearMap.ext (Lat.pe_facts (hp H χ).1 (he s) ((hc _ (τ s)).2.1 H χ)).1
  have hsum : epP H χ ρ = ∑ s, epP H χ ρ ∘ₗ eS (τ s) ρ := by
    refine hfix.symm.trans ?_
    apply LinearMap.ext
    intro z
    simp only [eGood, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  apply Nat.cast_injective (R := K)
  rw [Nat.cast_sum, ← LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hproj)]
  conv_lhs => rw [hsum, map_sum]
  exact Finset.sum_congr rfl fun s _ => LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr (hblock s))

/-- La borne sur chaque multiplicité se somme avec pour poids le rang
du bloc de base. Aucune hypothèse de comparaison des rangs totaux. -/
theorem rank_bound (hE : IdemE) (hP : IdemP) (hC : Core)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (N : ℕ) (β : ℝ) (hn : ∀ s, (N : ℝ) ≤ (1 + β) * (nS (τ s) H χ : ℝ)) :
    (N : ℝ) * (finrank K V : ℝ) ≤ (1 + β) * (finrank K W : ℝ) := by
  classical
  choose γ δ c Γ hcore using hC K G S T τ H₀ χ₀ H χ hτ hm
  obtain ⟨he, -⟩ := hE K G S T τ hτ Z ρ
  have hr (s : S) : finrank K (LinearMap.range (epP H χ ρ ∘ₗ eS (τ s) ρ)) =
      nS (τ s) H χ * finrank K (LinearMap.range (epP H₀ χ₀ ρ ∘ₗ eS (τ s) ρ)) :=
    (Lat.tr_of_core hP (hcore s) ρ (he s)).rank
  have hbase := projected_rank_sum hE hP τ ρ H₀ χ₀ hτ (by rw [hgood, LinearMap.comp_id])
  have htarget := projected_rank_sum hE hP τ ρ H χ hτ (by rw [hgood, LinearMap.comp_id])
  rw [← LinearMap.finrank_range_of_inj hj, h0, hbase,
      ← LinearMap.finrank_range_of_inj hi, h1, htarget,
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [hr s, Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hn s) (Nat.cast_nonneg _)

#print axioms projected_rank_sum
#print axioms rank_bound
end Cyrilumi.Blocs
end

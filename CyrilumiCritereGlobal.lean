import CyrilumiPlacesIndice

/-!
CYRILUMI · Critère global exact par représentants, générateurs et places
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
Le réseau source intervient par ses générateurs globaux. On n'impose
pas les inclusions entre images de réseaux avant localisation.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Doubles Cyrilumi.TypesLocaux Cyrilumi.Blocs
noncomputable section
namespace Cyrilumi.Cosets
variable {G K V Z : Type} [Group G] [Fintype G] [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup Z] [Module K Z] {n : ℕ}

theorem one_global_iff (H H₀ : Subgroup G) (d : G)
    (L : Place K → Submodule (𝓞 K) (Fin n → K))
    (I : (Fin n → K) →ₗ[K] Z) (hi : Function.Injective I) (z : Z) :
    (∃ v ∈ glueLat L, I v = (width H H₀ d : K) • z) ↔
    (∃ y ∈ glueLat L, I y = (Nat.card H : K) • z ∧
      ∀ w ∈ bad K (Nat.card (inter H H₀ d)), ∃ a ∈ allowed w,
        a • ((Nat.card (inter H H₀ d) : K)⁻¹ • y) ∈ L w) := by
  let c := Nat.card (inter H H₀ d)
  have hc : 0 < c := Nat.card_pos
  constructor
  · rintro ⟨v,hv,he⟩
    have hy : (c : K) • v ∈ glueLat L := by
      rw [Nat.cast_smul_eq_nsmul]
      exact (glueLat L).toAddSubmonoid.nsmul_mem hv c
    refine ⟨(c:K) • v,hy,?_,(glue_division_iff L c hc _ hy).mp ⟨v,hv,rfl⟩⟩
    unfold c
    rw [map_smul,he,smul_smul,mul_comm,← Nat.cast_mul,width_mul]
  · rintro ⟨y,hy,he,hw⟩
    exact (reuse_iff H H₀ d _ I hi z y hy he).mpr
      (fun _ => (glue_division_iff L c hc y hy).mpr hw)

theorem global_finite_iff (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (L : Place K → Submodule (𝓞 K) (Fin n → K))
    (J : V →ₗ[K] Z) (I : (Fin n → K) →ₗ[K] Z)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ)) (hi : Function.Injective I)
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Finset V) (span : Submodule.span (𝓞 K) (T : Set V) = A) :
    (∀ g x, x ∈ A → ∃ v ∈ glueLat L,
      I v = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) ↔
    (∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T,
      ∃ y ∈ glueLat L, I y = (Nat.card H : K) • epP H χ ρ (ρ d (J x)) ∧
      ∀ w ∈ bad K (Nat.card (inter H H₀ d)), ∃ a ∈ allowed w,
        a • ((Nat.card (inter H H₀ d) : K)⁻¹ • y) ∈ L w) := by
  have inv (d : G) (h : H) (k : H₀) :
      (width H H₀ ((h:G)*d*(k:G)) : K) = (width H H₀ d : K) := by
    rw [width_mul_left_right]
  rw [weighted_generators ρ H₀ χ₀ H χ A (glueLat L) J I
    (fun g => (width H H₀ g : K)) inv hJ S cover T span]
  constructor
  · intro test d hd hc x hx
    exact (one_global_iff H H₀ d L I hi _).mp (test d hd hc x hx)
  · intro test d hd hc x hx
    exact (one_global_iff H H₀ d L I hi _).mpr (test d hd hc x hx)

#print axioms one_global_iff
#print axioms global_finite_iff
end Cyrilumi.Cosets
end

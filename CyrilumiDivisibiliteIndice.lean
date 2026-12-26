import CyrilumiTestsIndice

/-!
CYRILUMI · Réemploi des témoins obtenus avec le coefficient |H|
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
On teste la divisibilité dans le réseau cible, pas seulement dans son
espace vectoriel. L'injectivité sert au sens nécessaire.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Doubles Cyrilumi.TypesLocaux
noncomputable section
namespace Cyrilumi.Cosets
variable {G K W Z : Type} [Group G] [Fintype G] [Field K] [NumberField K]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [AddCommGroup Z] [Module K Z]

/-- Le témoin déjà connu est à tester modulo cB, pour c l'ordre
de l'intersection. Lorsque c vaut un, il n'y a rien à tester. -/
theorem reuse_iff (H H₀ : Subgroup G) (d : G)
    (B : Submodule (𝓞 K) W) (I : W →ₗ[K] Z) (hi : Function.Injective I)
    (z : Z) (y : W) (hy : y ∈ B) (old : I y = (Nat.card H : K) • z) :
    (∃ v ∈ B, I v = (width H H₀ d : K) • z) ↔
    (1 < Nat.card (inter H H₀ d) →
      ∃ v ∈ B, y = (Nat.card (inter H H₀ d) : K) • v) := by
  have pos := Nat.card_pos (α := inter H H₀ d)
  have he : I y = (Nat.card (inter H H₀ d) : K) • ((width H H₀ d : K) • z) := by
    rw [old, smul_smul, mul_comm, ← Nat.cast_mul, width_mul]
  constructor
  · rintro ⟨v,hv,eq⟩ _
    refine ⟨v,hv,hi ?_⟩
    rw [he, map_smul, eq]
  · intro test
    by_cases h : 1 < Nat.card (inter H H₀ d)
    · obtain ⟨v,hv,eq⟩ := test h
      rw [eq,map_smul] at he
      have hn : (Nat.card (inter H H₀ d) : K) ≠ 0 := by exact_mod_cast pos.ne'
      exact ⟨v,hv,smul_right_injective Z hn he⟩
    · have h1 : Nat.card (inter H H₀ d) = 1 := by omega
      rw [h1, Nat.cast_one, one_smul] at he
      exact ⟨y,hy,he⟩

section Local
variable [StarRing K] {Bs : DefBase K} {Df Dt : DefSide Bs}

/-- Une fois les anciens tests établis, seules les classes compatibles
d'intersection non triviale peuvent opposer un obstacle supplémentaire. -/
theorem residual_iff (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : IndefData Df) (B : IndefData Dt)
    (J : (Fin A.D → K) →ₗ[K] Z) (I : (Fin B.D → K) →ₗ[K] Z)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ)) (hi : Function.Injective I)
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Bs.Tup → Finset (Fin A.D → K))
    (span : ∀ t, Submodule.span (𝓞 K) (T t : Set (Fin A.D → K)) = localLat A t)
    (old : ∀ p ∈ pairs A B, ∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T p.1,
      ∃ y ∈ localLat B p.2, I y = (Nat.card H : K) • epP H χ ρ (ρ d (J x))) :
    (∀ p ∈ pairs A B, ∀ g x, x ∈ localLat A p.1 → ∃ v ∈ localLat B p.2,
      I v = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) ↔
    (∀ p ∈ pairs A B, ∀ d ∈ S, compatible H₀ χ₀ H χ d →
      1 < Nat.card (inter H H₀ d) → ∀ x ∈ T p.1, ∀ y ∈ localLat B p.2,
      I y = (Nat.card H : K) • epP H χ ρ (ρ d (J x)) →
      ∃ v ∈ localLat B p.2, y = (Nat.card (inter H H₀ d) : K) • v) := by
  rw [finite_width_iff ρ H₀ χ₀ H χ A B J I hJ S cover T span]
  constructor
  · intro test p hp d hd hc h x hx y hy he
    exact (reuse_iff H H₀ d _ I hi _ y hy he).mp (test p hp d hd hc x hx) h
  · intro check p hp d hd hc x hx
    obtain ⟨y,hy,he⟩ := old p hp d hd hc x hx
    exact (reuse_iff H H₀ d _ I hi _ y hy he).mpr
      (fun h => check p hp d hd hc h x hx y hy he)
end Local

#print axioms reuse_iff
#print axioms residual_iff
end Cyrilumi.Cosets
end

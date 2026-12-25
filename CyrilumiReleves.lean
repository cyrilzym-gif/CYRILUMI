import CyrilumiClasses
import CyrilumiTypesLocaux

/-!
CYRILUMI · Relèvement avant projection et somme sur les classes
Cyril Szymanski avec ChatGPT et Codex. L'argument de réseau s'inspire de
CxPassSand.lean (Alpöge et Claude, ab0b7522). Le coefficient de projection
est ici l'indice de l'intersection, variable avec le translaté. La saturation
est demandée avant projection. Son transfert automatique après projection
n'est pas supposé.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Cyrilumi.Doubles Cyrilumi.TypesLocaux Cyrilumi.Blocs
noncomputable section
namespace Cyrilumi.Cosets
variable {G K U Z V W : Type} [Group G] [Fintype G] [Field K] [NumberField K]
  [AddCommGroup U] [Module K U] [Module (𝓞 K) U] [IsScalarTower (𝓞 K) K U]
  [AddCommGroup Z] [Module K Z]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [AddCommGroup W] [Module K W] [Module (𝓞 K) W]

open Classical in
theorem sum_reduced (ρ : Representation K G U) (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ)
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) (g : G) (hc : compatible H₀ χ₀ H χ g)
    (u : U) (hu : ∀ k : H₀, ρ (k:G) u = coeff χ₀ k • u) :
    (width H H₀ g : K) • epP H χ ρ (ρ g u) =
      ∑ q : H ⧸ inter H H₀ g, coeff χ q.out⁻¹ • ρ ((q.out:G)*g) u := by
  classical
  let C := inter H H₀ g
  let F (h : H) := coeff χ h⁻¹ • ρ ((h:G)*g) u
  have he : (Nat.card H : K) • epP H χ ρ (ρ g u) = ∑ h : H, F h := by
    have hh : (Nat.card H : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
    unfold epP
    rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hh, one_smul, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro h _
    unfold F
    rw [LinearMap.smul_apply, map_mul ρ, Module.End.mul_apply]
    rfl
  have hsum := sum_cosets (K := K) C F (right_fixed ρ H₀ χ₀ H χ g hc u hu)
  have hn : (Nat.card C : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := C)).ne'
  apply smul_right_injective U hn
  change (Nat.card (inter H H₀ g) : K) • ((width H H₀ g : K) • epP H χ ρ (ρ g u)) =
    (Nat.card C : K) • ∑ q : H ⧸ C, F q.out
  rw [smul_smul, mul_comm, ← Nat.cast_mul, width_mul, he]
  exact hsum

theorem integral_reduced (ρ : Representation K G U) (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ)
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) (g : G) (hc : compatible H₀ χ₀ H χ g)
    (M : Submodule (𝓞 K) U) (hs : ∀ d, ∀ z ∈ M, ρ d z ∈ M)
    (u : U) (hm : u ∈ M) (hu : ∀ k : H₀, ρ (k:G) u = coeff χ₀ k • u) :
    (width H H₀ g : K) • epP H χ ρ (ρ g u) ∈ M := by
  classical
  rw [sum_reduced ρ H₀ χ₀ H χ g hc u hu]
  apply M.sum_mem
  intro q _
  let b := ((χ q.out⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  change (b : K) • ρ ((q.out:G)*g) u ∈ M
  rw [IsScalarTower.algebraMap_smul K b]
  exact M.smul_mem b (hs _ _ hm)

theorem project_comm (σ : Representation K G U) (ρ : Representation K G Z)
    (π : U →ₗ[K] Z) (equiv : ∀ g u, π (σ g u) = ρ g (π u))
    (H : Subgroup G) (χ : H →* (𝓞 K)ˣ) (z : U) :
    π (epP H χ σ z) = epP H χ ρ (π z) := by
  classical
  unfold epP
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, equiv]

theorem from_lifts (σ : Representation K G U) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (M : Submodule (𝓞 K) U) (hs : ∀ d, ∀ z ∈ M, σ d z ∈ M)
    (π : U →ₗ[K] Z) (equiv : ∀ g u, π (σ g u) = ρ g (π u))
    (source : ∀ x ∈ A, ∃ u ∈ M, π u = J x ∧ ∀ k : H₀, σ (k:G) u = coeff χ₀ k • u)
    (target : ∀ w ∈ M, w ∈ LinearMap.range (epP H χ σ) → ∃ y ∈ B, I y = π w)
    (g : G) (x : V) (hx : x ∈ A) :
    ∃ y ∈ B, I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x)) := by
  by_cases hc : compatible H₀ χ₀ H χ g
  · obtain ⟨u,hm,hu,hk⟩ := source x hx
    have hh := integral_reduced σ H₀ χ₀ H χ g hc M hs u hm hk
    obtain ⟨y,hy,he⟩ := target _ hh ((LinearMap.range (epP H χ σ)).smul_mem _ ⟨_,rfl⟩)
    rw [map_smul,project_comm σ ρ π equiv,equiv,hu] at he
    exact ⟨y,hy,he⟩
  · exact ⟨0,B.zero_mem,by rw [vanishes ρ H₀ χ₀ H χ J hJ g hc x, smul_zero, map_zero]⟩

#print axioms sum_reduced
#print axioms integral_reduced
#print axioms project_comm
#print axioms from_lifts
end Cyrilumi.Cosets
end

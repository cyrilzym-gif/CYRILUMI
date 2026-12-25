import CyrilumiOrbites

/-!
CYRILUMI · Des orbites aux doubles classes de H et H₀
Cyril Szymanski avec ChatGPT et Codex. L'opérateur epP est celui de
TransferStatement.lean, formalisation d'Alpöge et Claude, ab0b7522.
La covariance est le changement de variable usuel dans la moyenne.
On s'en sert pour restreindre le test d'intégralité au niveau des réseaux.
-/
open NumberField Formalism.IndefR.TransferLatticeStatement
noncomputable section
namespace Cyrilumi.Doubles
variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z]
    [Group G] [Fintype G]

def coeff {H : Subgroup G} (χ : H →* (𝓞 K)ˣ) : H →* K :=
  (algebraMap (𝓞 K) K).toMonoidHom.comp ((Units.coeHom (𝓞 K)).comp χ)

theorem left_action (ρ : Representation K G Z) (H : Subgroup G)
    (χ : H →* (𝓞 K)ˣ) (h : H) (z : Z) :
    ρ (h:G) (epP H χ ρ z) = coeff χ h • epP H χ ρ z := by
  classical
  unfold epP
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  rw [smul_comm (coeff χ h)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro x
  change coeff χ x⁻¹ • ρ (h:G) (ρ (x:G) z) =
    coeff χ h • coeff χ (h*x)⁻¹ • ρ ((h*x:H):G) z
  rw [smul_smul, mul_comm (coeff χ h), ← map_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one, Subgroup.coe_mul, map_mul, Module.End.mul_apply]

theorem right_action (ρ : Representation K G Z) (H : Subgroup G)
    (χ : H →* (𝓞 K)ˣ) (h : H) (z : Z) :
    epP H χ ρ (ρ (h:G) z) = coeff χ h • epP H χ ρ z := by
  classical
  unfold epP
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  rw [smul_comm (coeff χ h)]
  congr 1
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight h)
  intro x
  change coeff χ x⁻¹ • ρ (x:G) (ρ (h:G) z) =
    coeff χ h • coeff χ (x*h)⁻¹ • ρ ((x*h:H):G) z
  rw [smul_smul, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul,
    Subgroup.coe_mul, map_mul, Module.End.mul_apply]

theorem on_representatives (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (a : K)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G)) :
    (∀ g x, x ∈ A → ∃ y ∈ B, I y = a • epP H χ ρ (ρ g (J x))) ↔
    (∀ d ∈ S, ∀ x ∈ A, ∃ y ∈ B, I y = a • epP H χ ρ (ρ d (J x))) := by
  refine ⟨fun h d _ => h d, ?_⟩
  intro test g x hx
  obtain ⟨d,hd,h,k,rfl⟩ := cover g
  obtain ⟨y,hy,he⟩ := test d hd x hx
  have heig : ρ (k:G) (J x) = coeff χ₀ k • J x := by
    obtain ⟨u,hu⟩ := hJ (show J x ∈ LinearMap.range J from ⟨x,rfl⟩)
    rw [← hu, left_action]
  let b := ((χ₀ k : (𝓞 K)ˣ) : 𝓞 K) * ((χ h : (𝓞 K)ˣ) : 𝓞 K)
  refine ⟨b • y,B.smul_mem b hy,?_⟩
  rw [← IsScalarTower.algebraMap_smul K b y, map_smul, he, map_mul ρ, map_mul ρ,
    Module.End.mul_apply, Module.End.mul_apply, heig, map_smul, map_smul, map_smul,
    right_action, smul_comm (algebraMap (𝓞 K) K b) a, smul_smul (coeff χ₀ k)]
  unfold b
  rw [map_mul]
  rfl

def compatible (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (d : G) : Prop :=
  ∀ (h : H) (k : H₀), (h:G)*d = d*(k:G) → coeff χ h = coeff χ₀ k

theorem vanishes (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (d : G) (hn : ¬ compatible H₀ χ₀ H χ d) (x : V) :
    epP H χ ρ (ρ d (J x)) = 0 := by
  unfold compatible at hn
  push Not at hn
  obtain ⟨h,k,he,hne⟩ := hn
  have heig : ρ (k:G) (J x) = coeff χ₀ k • J x := by
    obtain ⟨u,hu⟩ := hJ (show J x ∈ LinearMap.range J from ⟨x,rfl⟩)
    rw [← hu, left_action]
  have h0 := congrArg (fun g => epP H χ ρ (ρ g (J x))) he
  rw [map_mul ρ, map_mul ρ, Module.End.mul_apply, Module.End.mul_apply,
    right_action, heig, map_smul, map_smul] at h0
  have hz := sub_eq_zero.mpr h0
  rw [← sub_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem on_generators (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (a : K)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Finset V) (span : Submodule.span (𝓞 K) (T : Set V) = A) :
    (∀ g x, x ∈ A → ∃ y ∈ B, I y = a • epP H χ ρ (ρ g (J x))) ↔
    (∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T,
      ∃ y ∈ B, I y = a • epP H χ ρ (ρ d (J x))) := by
  rw [on_representatives ρ H₀ χ₀ H χ A B J I a hJ S cover]
  refine ⟨fun h d hd _ x hx => h d hd x (span ▸ Submodule.subset_span (show x ∈ (T : Set V) from hx)),?_⟩
  intro test d hd x hx
  by_cases hc : compatible H₀ χ₀ H χ d
  · rw [← span] at hx
    induction hx using Submodule.span_induction with
    | mem u hu => exact test d hd hc u hu
    | zero => exact ⟨0,B.zero_mem,by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨y,hy,ey⟩ := hu
      obtain ⟨w,hw,ew⟩ := hv
      exact ⟨y+w,B.add_mem hy hw,by simp only [map_add,ey,ew,smul_add]⟩
    | smul b u _ hu =>
      obtain ⟨y,hy,ey⟩ := hu
      refine ⟨b • y,B.smul_mem b hy,?_⟩
      rw [← IsScalarTower.algebraMap_smul K b y, ← IsScalarTower.algebraMap_smul K b u,
        map_smul, ey, map_smul, map_smul, map_smul, smul_comm]
  · exact ⟨0,B.zero_mem,by rw [vanishes ρ H₀ χ₀ H χ J hJ d hc x, smul_zero, map_zero]⟩

#print axioms vanishes
#print axioms on_generators

#print axioms left_action
#print axioms right_action
#print axioms on_representatives
end Cyrilumi.Doubles
end

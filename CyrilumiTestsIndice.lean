import CyrilumiIndiceFini

/-!
CYRILUMI · Des représentants compatibles aux inclusions à coefficient variable
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.
Adaptation des preuves de CyrilumiDoubles à une fonction constante sur
chaque double classe. On ne divise aucun vecteur dans le réseau cible.
-/
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Doubles Cyrilumi.TypesLocaux
noncomputable section
namespace Cyrilumi.Cosets
variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z]
    [Group G] [Fintype G]

theorem weighted_representatives (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (a : G → K)
    (inv : ∀ (d : G) (h : H) (k : H₀), a ((h:G)*d*(k:G)) = a d)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G)) :
    (∀ g x, x ∈ A → ∃ y ∈ B, I y = a g • epP H χ ρ (ρ g (J x))) ↔
    (∀ d ∈ S, ∀ x ∈ A, ∃ y ∈ B, I y = a d • epP H χ ρ (ρ d (J x))) := by
  refine ⟨fun h d _ => h d, ?_⟩
  intro test g x hx
  obtain ⟨d,hd,h,k,rfl⟩ := cover g
  obtain ⟨y,hy,he⟩ := test d hd x hx
  have heig : ρ (k:G) (J x) = coeff χ₀ k • J x := by
    obtain ⟨u,hu⟩ := hJ (show J x ∈ LinearMap.range J from ⟨x,rfl⟩)
    rw [← hu, left_action]
  let b := ((χ₀ k : (𝓞 K)ˣ) : 𝓞 K) * ((χ h : (𝓞 K)ˣ) : 𝓞 K)
  refine ⟨b • y,B.smul_mem b hy,?_⟩
  rw [← IsScalarTower.algebraMap_smul K b y, map_smul, he, inv d h k, map_mul ρ, map_mul ρ,
    Module.End.mul_apply, Module.End.mul_apply, heig, map_smul, map_smul, map_smul,
    right_action, smul_comm (algebraMap (𝓞 K) K b) (a d), smul_smul (coeff χ₀ k)]
  unfold b
  rw [map_mul]
  rfl

theorem weighted_generators (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (a : G → K)
    (inv : ∀ (d : G) (h : H) (k : H₀), a ((h:G)*d*(k:G)) = a d)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Finset V) (span : Submodule.span (𝓞 K) (T : Set V) = A) :
    (∀ g x, x ∈ A → ∃ y ∈ B, I y = a g • epP H χ ρ (ρ g (J x))) ↔
    (∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T,
      ∃ y ∈ B, I y = a d • epP H χ ρ (ρ d (J x))) := by
  rw [weighted_representatives ρ H₀ χ₀ H χ A B J I a inv hJ S cover]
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


section Local
variable [StarRing K] {Bs : DefBase K} {Df Dt : DefSide Bs}

/-- Équivalence avant recollement. Aucune hypothèse de saturation
ou de relèvement n'est nécessaire pour cette équivalence. -/
theorem finite_width_iff (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (A : IndefData Df) (B : IndefData Dt)
    (J : (Fin A.D → K) →ₗ[K] Z) (I : (Fin B.D → K) →ₗ[K] Z)
    (hJ : LinearMap.range J ≤ LinearMap.range (epP H₀ χ₀ ρ))
    (S : Finset G) (cover : ∀ g : G, ∃ d ∈ S, ∃ (h : H) (k : H₀), g = (h:G)*d*(k:G))
    (T : Bs.Tup → Finset (Fin A.D → K))
    (span : ∀ t, Submodule.span (𝓞 K) (T t : Set (Fin A.D → K)) = localLat A t) :
    (∀ p ∈ pairs A B, ∀ g x, x ∈ localLat A p.1 → ∃ y ∈ localLat B p.2,
      I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) ↔
    (∀ p ∈ pairs A B, ∀ d ∈ S, compatible H₀ χ₀ H χ d → ∀ x ∈ T p.1,
      ∃ y ∈ localLat B p.2, I y = (width H H₀ d : K) • epP H χ ρ (ρ d (J x))) := by
  apply forall_congr'
  intro p
  apply forall_congr'
  intro _
  exact weighted_generators ρ H₀ χ₀ H χ (localLat A p.1) (localLat B p.2) J I
    (fun g => (width H H₀ g : K)) (fun d h k => by rw [width_mul_left_right])
    hJ S cover (T p.1) (span p.1)
end Local

#print axioms weighted_representatives
#print axioms weighted_generators
#print axioms finite_width_iff
end Cyrilumi.Cosets
end

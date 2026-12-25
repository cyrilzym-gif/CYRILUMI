import CyrilumiSeparation

/-!
CYRILUMI · Des cartes de la base vers le réseau de lignes
Cyril Szymanski avec ChatGPT et Codex. L'argument utilise la seconde
identité de reconstruction de CoreData de la formalisation Alpöge et
Claude, version ab0b7522. Les coefficients sont pris dans le corps K.
-/

open Finset NumberField Module
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer

noncomputable section
namespace Cyrilumi.Blocs
variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [Group G] [Fintype G]
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

/-- Le but est engendré par les images de N combinaisons. L'hypothèse
sur les multiplicités est seulement une majoration. -/
theorem generate (hE : IdemE) (hP : IdemP) (hC : Core)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (hi : Function.Injective I)
    (hfull : LinearMap.range (epP H₀ χ₀ ρ) ≤ LinearMap.range J)
    (hfix : ∀ y, epP H χ ρ (I y) = I y)
    (f : G → V →ₗ[K] W) (a : K) (ha : a ≠ 0)
    (hf : ∀ g x, I (f g x) = a • epP H χ ρ (ρ g (J x)))
    (N : ℕ) (hn : ∀ s, nS (τ s) H χ ≤ N) :
    ∃ F : Fin N → V →ₗ[K] W, (∀ i, F i ∈ Submodule.span K (Set.range f)) ∧
      ∀ U : Submodule K W, (∀ i x, F i x ∈ U) → ∀ y, y ∈ U := by
  classical
  choose γ δ c Γ hcore using hC K G S T τ H₀ χ₀ H χ hτ hm
  obtain ⟨he,ho⟩ := hE K G S T τ hτ Z ρ
  have hc := (hP K G Z ρ).1
  let d (s : S) (i : Fin N) : G :=
    if hi' : i.val < nS (τ s) H χ then γ s ⟨i.val,hi'⟩ else 1
  let F (i : Fin N) := ∑ s, slice (τ s) f (d s i)
  refine ⟨F, fun i => (Submodule.span K (Set.range f)).sum_mem
    (fun s _ => slice_mem (τ s) f (d s i)), ?_⟩
  intro U hU y
  let L := U.map I
  have block (s : S) : eS (τ s) ρ (I y) ∈ L := by
    let z := eS (τ s) ρ (I y)
    have hz : eS (τ s) ρ z = z := LinearMap.congr_fun (he s) (I y)
    have hp : epP H χ ρ z = z :=
      (LinearMap.congr_fun ((hc _ (τ s)).2.1 H χ) (I y)).symm.trans
        (congrArg (eS (τ s) ρ) (hfix y))
    have hrec := ((hcore s).2.2.2 Z ρ).2 z (by rw [hz,hp])
    change z ∈ L
    rw [← hrec]
    apply L.sum_mem
    intro j _
    apply L.sum_mem
    intro i _
    apply L.smul_mem
    let v := epP H₀ χ₀ ρ (ρ (δ s i) z)
    have hv : eS (τ s) ρ v = v := by
      have h1 : eS (τ s) ρ (ρ (δ s i) z) = ρ (δ s i) (eS (τ s) ρ z) :=
        LinearMap.congr_fun ((hc _ (τ s)).1 (δ s i)) z
      unfold v
      exact (LinearMap.congr_fun ((hc _ (τ s)).2.1 H₀ χ₀) (ρ (δ s i) z)).trans
        (congrArg (epP H₀ χ₀ ρ) (h1.trans (congrArg (ρ (δ s i)) hz)))
    have hvJ : v ∈ LinearMap.range J := hfull ⟨ρ (δ s i) z,rfl⟩
    obtain ⟨x,hx⟩ := hvJ
    let k : Fin N := ⟨j.val,lt_of_lt_of_le j.isLt (hn s)⟩
    have hdk : d s k = γ s j := by simp [d,k,j.isLt]
    have hfx : I (F k x) = a • epP H χ ρ (ρ (γ s j) v) := by
      simp only [F, LinearMap.sum_apply, map_sum, slice_formula _ ρ J I _ f a hf, hx]
      rw [Finset.sum_eq_single s]
      · rw [hv,hdk]
      · intro t _ hts
        have ht : eS (τ t) ρ v = 0 := by
          rw [← hv]
          exact LinearMap.congr_fun (ho t s hts) v
        rw [ht,map_zero,map_zero,smul_zero]
      · simp
    have key : I (F k x) ∈ L := Submodule.mem_map_of_mem (hU k x)
    rw [hfx] at key
    change epP H χ ρ (ρ (γ s j) v) ∈ L
    simpa only [smul_smul, inv_mul_cancel₀ ha,one_smul] using L.smul_mem a⁻¹ key
  have him : I y ∈ L := by
    have heq : eGood τ ρ (I y) = I y := by rw [hgood]; rfl
    rw [← heq]
    simp only [eGood,LinearMap.sum_apply]
    exact L.sum_mem (fun s _ => block s)
  obtain ⟨w,hw,heq⟩ := him
  exact hi heq ▸ hw

#print axioms generate
end Cyrilumi.Blocs
end

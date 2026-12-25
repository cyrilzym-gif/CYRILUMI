import Formalism.LocalToGlobal.IndefiniteReal.MemSpanOfSmulMem

/-!
CYRILUMI · 25 décembre 2026 · Séparation avec N coordonnées
Cyril Szymanski avec ChatGPT et Codex. On utilise les définitions de
TransferStatement, les hypothèses de AllPartsTransfer et le théorème
Lat.tr_of_core de la formalisation Alpöge et Claude, version ab0b7522.
La séparation est obtenue dans le sous-espace engendré par les applications
simples. Les combinaisons construites ne sont soumises à aucune borne métrique.
-/

open Finset NumberField Module
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer

noncomputable section
namespace Cyrilumi.Blocs

variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [Group G] [Fintype G]

section One
variable {T : Type} [AddCommGroup T] [Module K T]

def slice (τ : Representation K G T) (f : G → V →ₗ[K] W) (d : G) : V →ₗ[K] W :=
  (charOf τ 1 / (Fintype.card G : K)) • ∑ g : G, charOf τ g⁻¹ • f (d * g)

theorem slice_mem (τ : Representation K G T) (f : G → V →ₗ[K] W) (d : G) :
    slice τ f d ∈ Submodule.span K (Set.range f) := by
  let M := Submodule.span K (Set.range f)
  exact M.smul_mem _ (M.sum_mem (fun g _ =>
    M.smul_mem _ (Submodule.subset_span (Set.mem_range_self (d*g)))))

theorem slice_formula (τ : Representation K G T) (ρ : Representation K G Z)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (P : Z →ₗ[K] Z)
    (f : G → V →ₗ[K] W) (a : K) (hf : ∀ g x, I (f g x) = a • P (ρ g (J x)))
    (d : G) (x : V) :
    I (slice τ f d x) = a • P (ρ d (eS τ ρ (J x))) := by
  simp only [slice, eS, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, hf, map_mul, Module.End.mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [smul_smul]
  congr 1
  ring
end One

variable {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

/-- Le prix est payé avant la combinaison. On ne suppose ni une même
famille de translations dans chaque bloc, ni l'intégralité des projecteurs. -/
theorem separate (hE : IdemE) (hP : IdemP) (hC : Core)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (hj : Function.Injective J)
    (hfix : ∀ x, epP H χ ρ (J x) = J x)
    (f : G → V →ₗ[K] W) (a : K) (ha : a ≠ 0)
    (hf : ∀ g x, I (f g x) = a • epP H₀ χ₀ ρ (ρ g (J x)))
    (N : ℕ) (hn : ∀ s, nS (τ s) H χ ≤ N) :
    ∃ F : Fin N → V →ₗ[K] W, (∀ i, F i ∈ Submodule.span K (Set.range f)) ∧
      ∀ x, (∀ i, F i x = 0) → x = 0 := by
  classical
  choose γ δ c Γ hcore using hC K G S T τ H₀ χ₀ H χ hτ hm
  obtain ⟨he,ho⟩ := hE K G S T τ hτ Z ρ
  have hc := (hP K G Z ρ).1
  let d (s : S) (i : Fin N) : G :=
    if hi : i.val < nS (τ s) H χ then δ s ⟨i.val,hi⟩ else 1
  let F (i : Fin N) := ∑ s, slice (τ s) f (d s i)
  refine ⟨F, fun i => (Submodule.span K (Set.range f)).sum_mem
    (fun s _ => slice_mem (τ s) f (d s i)), ?_⟩
  intro x hx
  have comm (s : S) (g : G) (y : Z) :
      eS (τ s) ρ (epP H₀ χ₀ ρ (ρ g y)) = epP H₀ χ₀ ρ (ρ g (eS (τ s) ρ y)) := by
    have hu : eS (τ s) ρ (ρ g y) = ρ g (eS (τ s) ρ y) :=
      LinearMap.congr_fun ((hc _ (τ s)).1 g) y
    exact (LinearMap.congr_fun ((hc _ (τ s)).2.1 H₀ χ₀) (ρ g y)).trans
      (congrArg (epP H₀ χ₀ ρ) hu)
  have zero (s : S) : eS (τ s) ρ (J x) = 0 := by
    apply (Lat.tr_of_core hP (hcore s) ρ (he s)).inj_y
    · have h1 : eS (τ s) ρ (eS (τ s) ρ (J x)) = eS (τ s) ρ (J x) :=
        LinearMap.congr_fun (he s) _
      rw [LinearMap.comp_apply, h1]
      exact (LinearMap.congr_fun ((hc _ (τ s)).2.1 H χ) (J x)).symm.trans
        (congrArg (eS (τ s) ρ) (hfix x))
    intro j
    let i : Fin N := ⟨j.val,lt_of_lt_of_le j.isLt (hn s)⟩
    have hdi : d s i = δ s j := by simp [d, i, j.isLt]
    have hzero : eS (τ s) ρ (I (F i x)) = 0 := by rw [hx, map_zero, map_zero]
    simp only [F, LinearMap.sum_apply, map_sum,
      slice_formula _ ρ J I _ f a hf, map_smul, comm] at hzero
    rw [Finset.sum_eq_single s] at hzero
    · have h1 : eS (τ s) ρ (eS (τ s) ρ (J x)) = eS (τ s) ρ (J x) :=
        LinearMap.congr_fun (he s) _
      rw [h1, hdi] at hzero
      exact (smul_eq_zero.mp hzero).resolve_left ha
    · intro t _ hts
      have ht : eS (τ s) ρ (eS (τ t) ρ (J x)) = 0 :=
        LinearMap.congr_fun (ho s t (Ne.symm hts)) (J x)
      rw [ht, map_zero, map_zero, smul_zero]
    · simp
  apply hj
  have hsum : eGood τ ρ (J x) = J x := by rw [hgood]; rfl
  rw [map_zero, ← hsum]
  simp only [eGood, LinearMap.sum_apply, zero, Finset.sum_const_zero]

#print axioms slice_formula
#print axioms separate
end Cyrilumi.Blocs
end

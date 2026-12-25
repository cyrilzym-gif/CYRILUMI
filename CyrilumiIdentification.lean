import CyrilumiLocal

/-!
CYRILUMI · Identification du réseau de lignes
Cyril Szymanski avec ChatGPT et Codex. Les deux hypothèses sur φ reprennent
les champs lat et metric de HLatTie dans la formalisation Alpöge et Claude,
version ab0b7522. L'inclusion après multiplication par h vient de PSand.
-/

open NumberField Module
open Formalism.HermitianLatticesTheory (majAt normAt)
open Cyrilumi.QuotientHN (kFrame)

noncomputable section
namespace Cyrilumi.Blocs

variable {K W Z : Type} [Field K] [NumberField K] [StarRing K]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    {κ ξ : Type} [Fintype κ] [DecidableEq κ] [Fintype ξ] [DecidableEq ξ] {d : ℕ}

/-- Le plongement en coordonnées se transporte au réseau de lignes par
composition avec φ⁻¹. Le facteur h est conservé dans l'identité des normes
au carré et dans l'inclusion des réseaux. -/
theorem identify_target
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)
    (B : Submodule (𝓞 K) W) (L : Submodule (𝓞 K) (Fin d → K))
    (X : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ) (M : Submodule (𝓞 K) Z)
    (φ : (Fin d → K) ≃ₗ[K] W) (J : (Fin d → K) →ₗ[K] Z) (P : Z →ₗ[K] Z)
    (h : ℕ) (hh : 0 < h) (hU : ∀ v, IsUnit (U v).det)
    (hlat : B = L.map (φ.toLinearMap.restrictScalars (𝓞 K)))
    (hmetric : ∀ v x y, majAt c Y v (φ x) (φ y) =
      majAt (Pi.basisFun K (Fin d)) X v x y)
    (hj : Function.Injective J) (hrange : LinearMap.range J = LinearMap.range P)
    (he : ∀ v x y, majAt (Pi.basisFun K (Fin d)) X v x y =
      majAt u (kFrame (fun _ => (h : ℝ)) U) v (J x) (J y))
    (hsand : ∀ z ∈ M, z ∈ LinearMap.range P → ∃ x ∈ L, J x = (h : 𝓞 K) • z) :
    ∃ I : W →ₗ[K] Z, Function.Injective I ∧ LinearMap.range I = LinearMap.range P ∧
      (∀ v y, normAt u U v (I y) ^ 2 = (h : ℝ) * normAt c Y v y ^ 2) ∧
      ∀ z ∈ M, z ∈ LinearMap.range P → ∃ y ∈ B, I y = (h : K) • z := by
  let I := J ∘ₗ φ.symm.toLinearMap
  have hI (x : Fin d → K) : I (φ x) = J x := by
    change J (φ.symm (φ x)) = J x
    rw [φ.symm_apply_apply]
  refine ⟨I, hj.comp φ.symm.injective, ?_, ?_, ?_⟩
  · rw [← hrange]
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      exact ⟨φ.symm y, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨φ x, hI x⟩
  · apply from_embedding c Y u U hU I h hh
    intro v a b
    obtain ⟨x, rfl⟩ := φ.surjective a
    obtain ⟨y, rfl⟩ := φ.surjective b
    rw [hmetric, hI, hI, he]
  · intro z hz hp
    obtain ⟨x, hx, hJ⟩ := hsand z hz hp
    refine ⟨φ x, ?_, ?_⟩
    · rw [hlat]
      exact ⟨x, hx, rfl⟩
    · rw [hI, hJ, ← IsScalarTower.algebraMap_smul K (h : 𝓞 K) z, map_natCast]

#print axioms identify_target
end Cyrilumi.Blocs
end

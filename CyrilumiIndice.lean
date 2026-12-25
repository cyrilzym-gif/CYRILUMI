import CyrilumiLignes

/-!
CYRILUMI · 25 décembre 2026 · Transport avec un entier qui annule le quotient
Cyril Szymanski avec ChatGPT et Codex. L'argument de représentation utilise
les résultats d'Alpöge et Claude, version ab0b7522. L'hypothèse portant sur
l'entier r est globale. Aucune matrice de moyenne locale n'est demandée.
-/

open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN
noncomputable section
namespace Cyrilumi.Blocs

variable {K V W Z G : Type} [Field K] [NumberField K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
    [AddCommGroup Z] [Module K Z] [Module (𝓞 K) Z] [IsScalarTower (𝓞 K) K Z]
    [Group G] [Fintype G]

theorem integral_avg (ρ : Representation K G Z) (M : Submodule (𝓞 K) Z)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (z : Z) (hz : z ∈ M) :
    (Nat.card H:K) • epP H χ ρ z ∈ M := by
  classical
  have hc : (Nat.card H:K) ≠ 0 := by
    have hp : 0 < Nat.card H := Nat.card_pos
    exact_mod_cast hp.ne'
  unfold epP
  rw [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc, one_smul, LinearMap.sum_apply]
  apply M.sum_mem
  intro g _
  rw [LinearMap.smul_apply]
  let a := ((χ g⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  change (a:K) • ρ (g:G) z ∈ M
  rw [show (a:K) • ρ (g:G) z = a • ρ (g:G) z from IsScalarTower.algebraMap_smul K a _]
  exact M.smul_mem a (hst _ _ hz)

variable [StarRing K] [IsTotallyComplex K]
    {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)

theorem height_index (hX : ∀ v, IsUnit (X v).det) (hU : ∀ v, IsUnit (U v).det)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (Q : Z →ₗ[K] Z) (f : V →ₗ[K] W)
    (h₀ h₁ r : ℕ) (hr : 0 < r) (h0 : 0 < h₀) (h1 : 0 < h₁)
    (hj : ∀ v x, normAt u U v (J x) ^ 2 = (h₁:ℝ) * normAt b X v x ^ 2)
    (hi : ∀ v y, normAt u U v (I y) ^ 2 = (h₀:ℝ) * normAt c Y v y ^ 2)
    (hf : ∀ x, I (f x) = ((r*h₀:ℕ):K) • Q (J x))
    (hq : ∀ v, opNormAt u U u U v Q ≤ 1) :
    htMap b X c Y f ≤ Real.log ((h₀:ℝ) * h₁ * (r:ℝ)^2) := by
  have h0' : 0 < (h₀ : ℝ) := by exact_mod_cast h0
  have hg : 1 ≤ (h₀:ℝ) * h₁ * (r:ℝ)^2 := by
    have he : 1 ≤ h₀ * h₁ * r^2 := Nat.mul_pos (Nat.mul_pos h0 h1) (pow_pos hr _)
    exact_mod_cast he
  have hsq (v : InfinitePlace K) : opNormAt b X c Y v f ^ 2 ≤ ((h₀:ℝ) * h₁ * (r:ℝ)^2)^1 := by
    rw [pow_one]
    apply opNormAt_sq_le b X c Y hX v (IsTotallyComplex.isComplex v) f _
      (by positivity)
    intro x
    rw [← normAt_sq_eq_majAt, ← normAt_sq_eq_majAt]
    have hn : normAt u U v (Q (J x)) ≤ normAt u U v (J x) := by
      exact (PlaceOperatorNorms.normAt_map_le u U u U hU v Q (J x)).trans
        ((mul_le_mul_of_nonneg_right (hq v) (normAt_nonneg _ _ _ _)).trans (one_mul _).le)
    apply le_of_mul_le_mul_left _ h0'
    rw [← hi, hf, sq_nat]
    calc
      _ ≤ ((r*h₀:ℕ):ℝ)^2 * normAt u U v (J x)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normAt_nonneg _ _ _ _) hn 2) (sq_nonneg _)
      _ = _ := by rw [hj, Nat.cast_mul]; ring
  simpa only [Nat.cast_one,one_mul] using
    Cyrilumi.Passage.height_column b X c Y f _ hg 1 hsq


variable {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

theorem index_total
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W) (M : Submodule (𝓞 K) Z)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (N r : ℕ) (hr : 0 < r)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (hn : ∀ s, nS (τ s) H χ ≤ N)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (hr1 : LinearMap.range J ≤ LinearMap.range (epP H χ ρ))
    (hr0 : LinearMap.range (epP H₀ χ₀ ρ) ≤ LinearMap.range I)
    (hs1 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H:ℝ) * normAt b X v x ^ 2)
    (hs0 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H₀:ℝ) * normAt c Y v y ^ 2)
    (hsub : ∀ x ∈ A, J x ∈ M) (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx : ∀ z ∈ M, z ∈ LinearMap.range (epP H₀ χ₀ ρ) → ∃ y ∈ B, I y = (r:K) • z)
    (s : ℝ) :
    positiveTotal (realize b X) A
      (s + Real.log ((Nat.card H₀:ℝ) * Nat.card H * (r:ℝ)^2)) (slopeNormalisingConstant K) ≤
      (N:ℝ) * positiveTotal (realize c Y) B s (slopeNormalisingConstant K) := by
  let a : K := ((r * Nat.card H₀ : ℕ):K)
  have hc0 : 0 < Nat.card H₀ := Nat.card_pos
  have ha : a ≠ 0 := by
    unfold a
    exact_mod_cast (Nat.mul_pos hr hc0).ne'
  have havg : ∀ z ∈ M, ∃ y ∈ B, I y = a • epP H₀ χ₀ ρ z := by
    intro z hz
    have hu := integral_avg ρ M hst H₀ χ₀ z hz
    have he := hidx _ hu ((LinearMap.range (epP H₀ χ₀ ρ)).smul_mem _ ⟨z,rfl⟩)
    unfold a
    rw [Nat.cast_mul]
    simpa only [smul_smul] using he
  obtain ⟨f,hf,hmap⟩ := descend A B J I (epP H₀ χ₀ ρ) (fun g => ρ g) a hi hr0
    (fun _ : Unit => ({1} : Set K)) (fun _ => (M : Set Z)) (fun _ => (B : Set W))
    (fun g x hx _ => ⟨1,rfl,by rw [one_smul]; exact hst g _ (hsub x hx)⟩)
    (fun _ => havg) (by
      intro y hy
      obtain ⟨t,ht,hty⟩ := hy ()
      have ht' : t = 1 := ht
      rw [ht',one_smul] at hty
      exact hty)
  have hP : IdemP := idemP_of charFacts
  have hC : Core := core_of charFacts keyZero schur hP
  have hfix (x : V) : epP H χ ρ (J x) = J x := by
    have hu : J x ∈ LinearMap.range (epP H χ ρ) := hr1 ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hu
    rw [← hy]
    exact LinearMap.congr_fun (((hP K G Z ρ).2 H χ).1) y
  have hht (g : G) : htMap b X c Y (f g) ≤
      Real.log ((Nat.card H₀:ℝ) * Nat.card H * (r:ℝ)^2) :=
    height_index b X c Y u U hX hU J I (epP H₀ χ₀ ρ ∘ₗ ρ g) (f g)
      _ _ r hr hc0 Nat.card_pos hs1 hs0 (hf g)
      ((Formalism.IndefR.LatticeTransfer.metric K G Z ξ u U ρ hU hun).2 H₀ χ₀ g)
  obtain ⟨F,hmix,hinj⟩ := separate idemE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
    J I hj hfix f a ha hf N hn
  have hc := transport_span b X c Y A B hX hY hA hB f _ hmap hht F hmix
    (fun x _ => hinj x) s
  rw [Fintype.card_fin] at hc
  exact hc

#print axioms integral_avg
#print axioms height_index
#print axioms index_total
end Cyrilumi.Blocs
end

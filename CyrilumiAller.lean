import CyrilumiIndice
import CyrilumiCouvre
import CyrilumiCodim

/-!
CYRILUMI · Des inclusions à l'estimation de division renforcée
Cyril Szymanski avec ChatGPT et Codex. L'entrée de représentation utilise
la formalisation Alpöge et Claude, version ab0b7522. Les hypothèses sur les
rangs totaux et l'excès de base sont explicites.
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

open Cyrilumi.Paliers
variable [StarRing K] [IsTotallyComplex K]
    {ι κ ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (c : Basis κ K W) (Y : InfinitePlace K → Matrix κ κ ℂ)
    (u : Basis ξ K Z) (U : InfinitePlace K → Matrix ξ ξ ℂ)

def indexHeight (p q r : ℕ) := Real.log ((p:ℝ) * (q:ℝ) * (r:ℝ)^2)

private theorem index_maps
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W) (M : Submodule (𝓞 K) Z)
    (hX : ∀ v, IsUnit (X v).det)
    (ρ : Representation K G Z) (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (q r : ℕ) (hq : 0 < q) (hr : 0 < r)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hi : Function.Injective I)
    (hr0 : LinearMap.range (epP H₀ χ₀ ρ) ≤ LinearMap.range I)
    (hs1 : ∀ v x, normAt u U v (J x) ^ 2 = (q:ℝ) * normAt b X v x ^ 2)
    (hs0 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H₀:ℝ) * normAt c Y v y ^ 2)
    (hsub : ∀ x ∈ A, J x ∈ M) (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx : ∀ z ∈ M, z ∈ LinearMap.range (epP H₀ χ₀ ρ) → ∃ y ∈ B, I y = (r:K) • z)
    : ∃ (a : K) (f : G → V →ₗ[K] W), a ≠ 0 ∧
        (∀ g x, I (f g x) = a • epP H₀ χ₀ ρ (ρ g (J x))) ∧
        (∀ g, A.map ((f g).restrictScalars (𝓞 K)) ≤ B) ∧
        (∀ g, htMap b X c Y (f g) ≤ indexHeight (Nat.card H₀) q r) := by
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
  exact ⟨a,f,ha,hf,hmap,fun g =>
    height_index b X c Y u U hX hU J I (epP H₀ χ₀ ρ ∘ₗ ρ g) (f g)
      _ _ r hr hc0 hq hs1 hs0 (hf g)
      ((Formalism.IndefR.LatticeTransfer.metric K G Z ξ u U ρ hU hun).2 H₀ χ₀ g)⟩

variable {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

set_option maxHeartbeats 8000000 in
/-- Le transport de la base vers le réseau de lignes suffit pour conserver
le terme d'excès de l'arrivée dans l'inégalité sur les pentes duales. -/
theorem index_credit
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W) (M : Submodule (𝓞 K) Z)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (hsp : Submodule.span K (A : Set V) = ⊤)
    (htp : Submodule.span K (B : Set W) = ⊤)
    (hr : 0 < rDim (realize b X) A) (hs : 0 < rDim (realize c Y) B)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (N r₁ : ℕ) (hr1 : 0 < r₁)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (hn : ∀ s, nS (τ s) H χ ≤ N)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt c Y v y ^ 2)
    (hsub0 : ∀ x ∈ A, J x ∈ M)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) → ∃ y ∈ B, I y = (r₁:K) • z)
    (β t Q : ℝ) (hβ : 0 ≤ β)
    (hnr : (N:ℝ) * rDim (realize b X) A ≤ (1+β) * rDim (realize c Y) B)
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) ≤ Q)
    : muDef c.dualBasis (dualFrame Y) (dualLat B) +
        avgExcess (realize c Y) B (slopeNormalisingConstant K)
          (t-indexHeight (Nat.card H) (Nat.card H₀) r₁) ≤
      muDef b.dualBasis (dualFrame X) (dualLat A) + indexHeight (Nat.card H) (Nat.card H₀) r₁
        + β*Q + (1+β)*avgExcess (realize b X) A (slopeNormalisingConstant K) t := by
  let L := indexHeight (Nat.card H) (Nat.card H₀) r₁
  let g := slopeNormalisingConstant K
  have hP : IdemP := idemP_of charFacts
  have hC : Core := core_of charFacts keyZero schur hP
  have hfix (y : W) : epP H χ ρ (I y) = I y := by
    obtain ⟨z,hz⟩ := h1.le (show I y ∈ LinearMap.range I from ⟨y,rfl⟩)
    rw [← hz]
    exact LinearMap.congr_fun (((hP K G Z ρ).2 H χ).1) z
  have ha := (place_lattice_structure _ _ _ b X hX A hA).1
  have hb := (place_lattice_structure _ _ _ c Y hY B hB).1
  have lo (v : ℝ) : rDim (realize b X) A * (rDim (realize c Y) B -
      dimCut (realize c Y) B g (v-L)) ≤
      (1+β) * rDim (realize c Y) B * (rDim (realize b X) A - dimCut (realize b X) A g v) := by
    obtain ⟨a,f,ha',hf,hmap,hht⟩ := index_maps b X c Y u U A B M hX ρ H χ J I
      (Nat.card H₀) r₁ Nat.card_pos hr1 hU hun hi h1.ge hs0 hs1 hsub0 hst hidx1
    obtain ⟨F,hmix,hgen⟩ := generate idemE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
      J I hi h0.ge hfix f a ha' hf N hn
    have hc := codim_step b X c Y A B hX hY hA hB hsp htp f L hmap hht F hmix hgen v g
    rw [Fintype.card_fin] at hc
    have hv : 0 ≤ rDim (realize b X) A - dimCut (realize b X) A g v := by
      apply sub_nonneg.mpr
      unfold rDim dimCut
      rw [← normalised_at _ A ha]
      have hd := card_filter_le univ (fun j => v ≤ 2*slopeList (realize b X) A j+g)
      rw [card_univ,Fintype.card_fin] at hd
      exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_left hc hr.le,mul_le_mul_of_nonneg_right hnr hv]
  rw [dual_muHN b X A hX hA hsp hr,← sub_eq_add_neg] at hq
  rw [dual_muHN b X A hX hA hsp hr,dual_muHN c Y B hY hB htp hs]
  exact retain_ranks _ _ _ _ ha hb hr hs lo hβ hq

#print axioms index_maps
#print axioms index_credit
end Cyrilumi.Blocs
end

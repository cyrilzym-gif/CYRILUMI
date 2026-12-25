import CyrilumiClasses
import CyrilumiMargeOrbites

/-!
CYRILUMI · Passage à multiplicateurs dépendant de la double classe
Cyril Szymanski avec ChatGPT et Codex. L'interface de représentation est
celle de la formalisation Alpöge et Claude, ab0b7522. Le changement de
coefficient n'intervient que dans l'espace vectoriel des applications.
Les hauteurs et les inclusions sont contrôlées avant ce changement.
-/
open Cyrilumi.Cosets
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

set_option maxHeartbeats 8000000 in
theorem class_maps
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (hX : ∀ v, IsUnit (X v).det)
    (ρ : Representation K G Z) (H₀ H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hi : Function.Injective I)
    (hr0 : LinearMap.range (epP H χ ρ) ≤ LinearMap.range I)
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt c Y v y ^ 2)
    (havg : ∀ g x, x ∈ A → ∃ y ∈ B,
      I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) :
    ∃ (f : G → V →ₗ[K] W),
        (∀ g x, I (f g x) = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) ∧
        (∀ g, A.map ((f g).restrictScalars (𝓞 K)) ≤ B) ∧
        (∀ g, htMap b X c Y (f g) ≤ Real.log (Fintype.card G)) := by
  have one (g : G) : ∃ f : V →ₗ[K] W,
      (∀ x, I (f x) = (width H H₀ g : K) • epP H χ ρ (ρ g (J x))) ∧
      A.map (f.restrictScalars (𝓞 K)) ≤ B := by
    let Ω : Set Z := {z | ∃ x ∈ A, z = ρ g (J x)}
    obtain ⟨f,hf,hmap⟩ := descend A B J I (epP H χ ρ) (fun _ : Unit => ρ g)
      (width H H₀ g : K) hi hr0
      (fun _ : Unit => ({1} : Set K)) (fun _ => Ω) (fun _ => (B : Set W))
      (fun _ x hx _ => ⟨1,rfl,by rw [one_smul]; exact ⟨x,hx,rfl⟩⟩)
      (by
        intro _ z hz
        obtain ⟨x,hx,rfl⟩ := hz
        exact havg g x hx) (by
        intro y hy
        obtain ⟨t,ht,hty⟩ := hy ()
        have ht' : t = 1 := ht
        rw [ht',one_smul] at hty
        exact hty)
    exact ⟨f (),hf (),hmap ()⟩
  choose f hf hmap using one
  refine ⟨f,hf,hmap,fun g => ?_⟩
  have ht := height_factors_pow b X c Y u U hX hU J I (epP H χ ρ ∘ₗ ρ g) (f g)
    (Fintype.card G) (width H H₀ g) 1 Fintype.card_pos
    (fun _ => (Nat.card H : ℝ)) (fun _ => (Nat.card H₀ : ℝ))
    (fun _ => Nat.cast_pos.mpr Nat.card_pos)
    (fun _ => by simpa only [pow_one] using width_budget H H₀ g)
    (fun v x => (hs0 v x).le) (fun v y => (hs1 v y).ge) (hf g)
    ((Formalism.IndefR.LatticeTransfer.metric K G Z ξ u U ρ hU hun).2 H χ g)
  simpa only [Nat.cast_one,one_mul] using ht

variable {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module K (T s)] [∀ s, FiniteDimensional K (T s)]

set_option maxHeartbeats 8000000 in
/-- Le transport de la base vers le réseau de lignes suffit pour conserver
le terme d'excès de l'arrivée dans l'inégalité sur les pentes duales. -/
theorem class_credit
    (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (hX : ∀ v, IsUnit (X v).det) (hY : ∀ v, IsUnit (Y v).det)
    (hA : A.FG) (hB : B.FG) (hsp : Submodule.span K (A : Set V) = ⊤)
    (htp : Submodule.span K (B : Set W) = ⊤)
    (hr : 0 < rDim (realize b X) A) (hs : 0 < rDim (realize c Y) B)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] Z) (I : W →ₗ[K] Z) (N : ℕ)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (hn : ∀ s, nS (τ s) H χ ≤ N)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt c Y v y ^ 2)
    (havg : ∀ g x, x ∈ A → ∃ y ∈ B,
      I y = (width H H₀ g : K) • epP H χ ρ (ρ g (J x)))
    (β t Q : ℝ) (hβ : 0 ≤ β)
    (hnr : (N:ℝ) * rDim (realize b X) A ≤ (1+β) * rDim (realize c Y) B)
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) ≤ Q)
    : muDef c.dualBasis (dualFrame Y) (dualLat B) +
        avgExcess (realize c Y) B (slopeNormalisingConstant K)
          (t-Real.log (Fintype.card G)) ≤
      muDef b.dualBasis (dualFrame X) (dualLat A) + Real.log (Fintype.card G)
        + β*Q + (1+β)*avgExcess (realize b X) A (slopeNormalisingConstant K) t := by
  let L := Real.log (Fintype.card G)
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
    obtain ⟨f,hf,hmap,hht⟩ := class_maps b X c Y u U A B hX ρ H₀ H χ J I
      hU hun hi h1.ge hs0 hs1 havg
    let f' (d : G) := (width H H₀ d : K)⁻¹ • f d
    have hh (d : G) (x : V) : I (f' d x) = (1:K) • epP H χ ρ (ρ d (J x)) := by
      have hp : (width H H₀ d : K) ≠ 0 := by exact_mod_cast (width_pos H H₀ d).ne'
      unfold f'
      rw [LinearMap.smul_apply,map_smul,hf,smul_smul,inv_mul_cancel₀ hp]
    obtain ⟨F,hmix',hgen⟩ := generate idemE hP hC τ ρ H₀ χ₀ H χ hτ hm hgood
      J I hi h0.ge hfix f' 1 one_ne_zero hh N hn
    have incl : Submodule.span K (Set.range f') ≤ Submodule.span K (Set.range f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self d))
    have hmix i := incl (hmix' i)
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

#print axioms class_maps
#print axioms class_credit
end Cyrilumi.Blocs
end

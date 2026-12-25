import CyrilumiMatrices

/-!
CYRILUMI · Des réseaux de blocs au transport par doubles classes
Cyril Szymanski avec ChatGPT et Codex. L'orthogonalité, les espaces de
niveau et la réalisation des réseaux sont ceux de la formalisation Alpöge
et Claude (ab0b7522), notamment CxPassSand.lean et RowLat.lean. La preuve
travaille sur le vecteur entier avant projection et conserve le facteur
d'indice à travers la projection. Elle demande un même bloc B, un même X
et un même sous-espace stable Z pour les deux niveaux.
-/
noncomputable section
namespace Cyrilumi.BlocsEntiers

open NumberField Module Formalism.L2.DIV Formalism.DivisionValues
open Formalism.IndefR.CxPass.Sand
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp)
open Cyrilumi.Cosets
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
    {Pl : Type} (B : BlockDat K G Pl)
    {v : InfinitePlace K} (hv : IsConjAt v) {s : ℕ} (hB : B.Ok s)
    {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ)
    (Z : Submodule K B.S.Forms) (hZ : ∀ g, Z ≤ Z.comap (B.r g))

include hv hB hX hZ in
theorem within_full (P : Subgroup G) (ψ : P →* Kˣ) (f : Fin (B.nV ⟨X,P,ψ⟩) → K) :
    IsPr B.S.H (Wl B (Lvl.full X) Z) (B.vE ⟨X,P,ψ⟩ *ᵥ f) (Phi B ⟨X,P,ψ⟩ Z f) := by
  have hx := (range_vE_lvl B hX P ψ).le
    (show B.vE ⟨X,P,ψ⟩ *ᵥ f ∈ LinearMap.range (B.vE ⟨X,P,ψ⟩).mulVecLin from ⟨f,rfl⟩)
  obtain ⟨t,ht⟩ := (range_vE_full B X).ge hx.1
  rw [Matrix.mulVecLin_apply] at ht
  have hp := isPr_Phi B hv hB (Lvl.full X) hX Z t
  rw [ht] at hp
  have hu := (isPr_down B hv hB hX Z hZ P ψ hp hx.2).unique
    (aniso hv (hB.hpos v)) (isPr_Phi B hv hB ⟨X,P,ψ⟩ hX Z f)
  rw [← hu]
  exact hp

include hv hB hX hZ in
theorem projected_scaled {u p : Fin B.S.dim → K}
    (hu : u ∈ LinearMap.range (B.S.gaMat B.r (idemOf X)).mulVecLin)
    (hp : IsPr B.S.H (Wl B (Lvl.full X) Z) u p)
    (P : Subgroup G) (ψ : P →* Kˣ) (a : K)
    (hint : a • (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ u) ∈ B.S.nabLat) :
    ∃ y ∈ B.abelian₂ ⟨X,P,ψ⟩ Z,
      B.toF ⟨X,P,ψ⟩ Z y = a • epOp B.r ⟨P,ψ⟩ (B.S.basis.equivFun.symm p) := by
  let w := a • (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ u)
  have he : w ∈ LinearMap.range (B.S.gaMat B.r (idemOf X)).mulVecLin :=
    Submodule.smul_mem _ a (gaMat_mem B (fun g z hz => action_preserves_idempotent_range B hX g hz)
      (lvlIdem P ψ) hu)
  have hl : w ∈ B.S.lvlPart B.r P ψ := by
    rw [← level_part_spec K B.S G B.r P ψ]
    exact Submodule.smul_mem _ a ⟨u,rfl⟩
  obtain ⟨t,ht⟩ := (range_vE_lvl B hX P ψ).ge ⟨he,hl⟩
  rw [Matrix.mulVecLin_apply] at ht
  have hm : t ∈ B.Mt ⟨X,P,ψ⟩ := by
    change B.vE ⟨X,P,ψ⟩ *ᵥ t ∈ B.S.nabLat
    rw [ht]
    exact hint
  have heq := isPr_Phi B hv hB ⟨X,P,ψ⟩ hX Z t
  rw [ht] at heq
  have hd := isPr_down B hv hB hX Z hZ P ψ ((isPr_e B hv hB hX Z hZ P ψ hp).smul a) hl
  have hi := heq.unique (aniso hv (hB.hpos v)) hd
  refine ⟨B.Pq ⟨X,P,ψ⟩ Z *ᵥ t, ⟨t,hm,rfl⟩, ?_⟩
  rw [toF_eq,hi,ep_forms,map_smul]

include hv hB hX hZ in
theorem block_transport (P₀ : Subgroup G) (ψ₀ : P₀ →* Kˣ) (P : Subgroup G) (ψ : P →* Kˣ)
    (g : G) (x : Fin (B.dZ ⟨X,P₀,ψ₀⟩ Z) → K) (hx : x ∈ B.abelian₂ ⟨X,P₀,ψ₀⟩ Z) :
    ∃ y ∈ B.abelian₂ ⟨X,P,ψ⟩ Z,
      B.toF ⟨X,P,ψ⟩ Z y =
        (width P P₀ g : K) • epOp B.r ⟨P,ψ⟩ (B.r g (B.toF ⟨X,P₀,ψ₀⟩ Z x)) := by
  obtain ⟨f,hf,rfl⟩ := hx
  let z := B.vE ⟨X,P₀,ψ₀⟩ *ᵥ f
  have hz := (range_vE_lvl B hX P₀ ψ₀).le
    (show z ∈ LinearMap.range (B.vE ⟨X,P₀,ψ₀⟩).mulVecLin from ⟨f,rfl⟩)
  have he := action_preserves_idempotent_range B hX g hz.1
  have ha : B.S.H * B.S.actMat B.r g = (B.S.actMat B.r g⁻¹)ᴴ * B.S.H := by
    rw [CSD.actMat_adj B.S B.r hB.act g⁻¹, inv_inv]
  have hp := (within_full B hv hB hX Z hZ P₀ ψ₀ f).map
    (actMat_alt B hX hZ g) (actMat_alt B hX hZ g⁻¹) ha
  have hi := raw_integral B hB P₀ ψ₀ P ψ g z hf hz.2
  have h := projected_scaled B hv hB hX Z hZ he hp P ψ _ hi
  simp only [← equivFun_symm_act, ← toF_eq] at h
  exact h

#print axioms within_full
#print axioms projected_scaled
#print axioms block_transport
end Cyrilumi.BlocsEntiers
end

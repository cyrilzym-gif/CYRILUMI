import BlocsLocaux

/-!
CYRILUMI · Intégralité au niveau des formes et des matrices
Cyril Szymanski avec ChatGPT et Codex.
Données BlockDat et projecteurs de la formalisation Alpöge et Claude,
révision ab0b7522. Le passage de la matrice de niveau au projecteur de
caractère emploie la formule M_eq de CxPassSand.lean (244–258).
-/
noncomputable section
namespace Cyrilumi.BlocsEntiers

open NumberField Module Formalism.L2.DIV Formalism.DivisionValues
open Formalism.IndefR.CxPass.Sand
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp)
open Cyrilumi.Cotes.Representations Cyrilumi.Cosets Cyrilumi.Doubles
open scoped Matrix

variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
    {Pl : Type} (B : BlockDat K G Pl)

def coords : Representation K G (Fin B.S.dim → K) where
  toFun g := (B.S.actMat B.r g).mulVecLin
  map_one' := by
    change (B.S.actHom B.r 1).mulVecLin = 1
    rw [map_one]
    ext x
    simp
  map_mul' := by
    intro g k
    change (B.S.actHom B.r (g*k)).mulVecLin =
      (B.S.actHom B.r g).mulVecLin * (B.S.actHom B.r k).mulVecLin
    rw [map_mul]
    apply LinearMap.ext
    intro x
    simp only [Module.End.mul_apply,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec]

theorem ep_matrix (P : Subgroup G) (ψ : P →* Kˣ) :
    epOp (coords B) ⟨P,ψ⟩ = (B.S.gaMat B.r (lvlIdem P ψ)).mulVecLin := by
  letI : Fintype P := Fintype.ofFinite P
  have hn : (Nat.card P : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  apply LinearMap.ext
  intro x
  apply smul_right_injective (Fin B.S.dim → K) hn
  change (Nat.card P : K) • epOp (coords B) ⟨P,ψ⟩ x =
    (Nat.card P : K) • (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ x)
  rw [← Matrix.smul_mulVec, ← M_eq B P ψ, Matrix.sum_mulVec]
  unfold epOp
  simp only [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hn, one_smul,
    LinearMap.sum_apply, Matrix.smul_mulVec, map_inv]
  rfl

theorem ep_forms (P : Subgroup G) (ψ : P →* Kˣ) (x : Fin B.S.dim → K) :
    epOp B.r ⟨P,ψ⟩ (B.S.basis.equivFun.symm x) =
    B.S.basis.equivFun.symm (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ x) := by
  change _ = B.S.basis.equivFun.symm ((B.S.gaMat B.r (lvlIdem P ψ)).mulVecLin x)
  rw [← ep_matrix]
  unfold epOp
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,equivFun_symm_act]
  rfl

theorem raw_integral {s : ℕ} (hB : B.Ok s)
    (P₀ : Subgroup G) (ψ₀ : P₀ →* Kˣ) (P : Subgroup G) (ψ : P →* Kˣ)
    (g : G) (x : Fin B.S.dim → K) (hx : x ∈ B.S.nabLat) (hl : x ∈ B.S.lvlPart B.r P₀ ψ₀) :
    (width P P₀ g : K) • (B.S.gaMat B.r (lvlIdem P ψ) *ᵥ (B.S.actMat B.r g *ᵥ x)) ∈
      B.S.nabLat := by
  obtain ⟨χ₀,hχ₀⟩ := liftChar K P₀ ψ₀
  obtain ⟨χ,hχ⟩ := liftChar K P ψ
  have eq₀ := ep_matrix B P₀ ψ₀
  have eq := ep_matrix B P ψ
  rw [Integral.epOp_eq_epP (coords B) P₀ ψ₀ χ₀ hχ₀] at eq₀
  rw [Integral.epOp_eq_epP (coords B) P ψ χ hχ] at eq
  change (width P P₀ g : K) • (B.S.gaMat B.r (lvlIdem P ψ)).mulVecLin (coords B g x) ∈ _
  rw [← eq]
  by_cases hc : compatible P₀ χ₀ P χ g
  · apply integral_reduced (coords B) P₀ χ₀ P χ g hc B.S.nabLat _ x hx
    · intro k
      change B.S.actMat B.r (k:G) *ᵥ x = (((χ₀ k : (𝓞 K)ˣ) : 𝓞 K) : K) • x
      rw [hχ₀]
      exact hl k
    · exact fun d => (action_preserves_lattice K B.S G B.r hB.act d).1
  · have hfix : epP P₀ χ₀ (coords B) x = x := by
      rw [eq₀,Matrix.mulVecLin_apply]
      exact B.S.lvlIdem_mulVec_of_mem B.r P₀ ψ₀ x hl
    have hz := vanishes (coords B) P₀ χ₀ P χ (epP P₀ χ₀ (coords B)) le_rfl g hc x
    rw [hfix] at hz
    rw [hz,smul_zero]
    exact B.S.nabLat.zero_mem

#print axioms ep_matrix
#print axioms ep_forms
#print axioms raw_integral
end Cyrilumi.BlocsEntiers
end

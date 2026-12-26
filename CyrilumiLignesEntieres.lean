import CyrilumiTransfertEntier

/-!
CYRILUMI · Des matrices de lignes aux deux comparaisons de blocs
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Interfaces inspirées de InBlock, RowGSurj et PartsOrth dans la formalisation
Alpöge et Claude, ab0b7522. Les données de lignes sont explicites.
-/
open NumberField Module Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.BlocsEntiers Cyrilumi.TypesLocaux
open scoped Matrix
noncomputable section
namespace Cyrilumi.Transfert

section Scalars
variable {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module ℂ E]

/-- Les deux applications semi-linéaires utilisent le même plongement. -/
def along (σ : K →+* ℂ) (f : V →ₛₗ[σ] E) :
    letI : Module K E := Module.compHom E σ
    V →ₗ[K] E :=
  letI : Module K E := Module.compHom E σ
  { toFun := f, map_add' := f.map_add, map_smul' := fun a x => f.map_smulₛₗ a x }
end Scalars

variable {K G V : Type} [Field K] [NumberField K] [StarRing K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] {d₀ d : ℕ}

set_option maxHeartbeats 8000000 in
/-- Les relations de changement de coordonnées aux deux niveaux
suffisent. Il n'y a pas d'hypothèse de relèvement d'une moyenne. -/
theorem shared_of_rows
    (ρ : Representation K G V)
    (P₀ : Subgroup G) (ψ₀ : P₀ →* Kˣ) (P : Subgroup G) (ψ : P →* Kˣ)
    (J : (Fin d₀ → K) →ₗ[K] V) (I : (Fin d → K) →ₗ[K] V)
    {Pl W U : Type} [AddCommGroup W] [Module ℂ W]
    (B : BlockDat K G Pl) {v : InfinitePlace K} (hv : IsConjAt v)
    {s : ℕ} (hB : B.Ok s) {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ)
    (Z : Submodule K B.S.Forms) (hZ : ∀ g, Z ≤ Z.comap (B.r g))
    (R₀ : Matrix (Fin d₀) (Fin (B.dZ ⟨X,P₀,ψ₀⟩ Z)) K)
    (R : Matrix (Fin d) (Fin (B.dZ ⟨X,P,ψ⟩ Z)) K)
    (σ : K →+* ℂ) (u : V →ₛₗ[σ] W) (hu : Function.Injective u)
    (j : B.S.Forms →ₛₗ[σ] W) (action : G → W → W)
    (cg : U → B.S.Forms) (rg : U → V)
    (t₀ : (Fin (B.dZ ⟨X,P₀,ψ₀⟩ Z) → K) → U)
    (t₁ : (Fin (B.dZ ⟨X,P,ψ⟩ Z) → K) → U)
    (key : ∀ a, u (rg a) = j (cg a))
    (src : ∀ x, cg (t₀ x) = B.toF ⟨X,P₀,ψ₀⟩ Z x)
    (dst : ∀ x, cg (t₁ x) = B.toF ⟨X,P,ψ⟩ Z x)
    (row₀ : ∀ x, J (R₀ *ᵥ x) = rg (t₀ x))
    (row₁ : ∀ x, I (R *ᵥ x) = rg (t₁ x))
    (act : ∀ g y, u (ρ g y) = action g (u y))
    (equiv : ∀ g z, action g (j z) = j (B.r g z)) :
    Shared ρ P₀ ψ₀ P ψ J I (matLat R₀ (B.abelian₂ ⟨X,P₀,ψ₀⟩ Z))
      (matLat R (B.abelian₂ ⟨X,P,ψ⟩ Z)) := by
  letI : Module K W := Module.compHom W σ
  refine Shared.of_rows B hv hB hX Z hZ R₀ R le_rfl le_rfl
    (along σ u) hu (along σ j) ?_ ?_
  · intro g x
    change u (ρ g (J (R₀ *ᵥ x))) = j (B.r g (B.toF ⟨X,P₀,ψ₀⟩ Z x))
    rw [act,row₀,key,src,equiv]
  · intro x
    change u (I (R *ᵥ x)) = j (B.toF ⟨X,P,ψ⟩ Z x)
    rw [row₁,key,dst]

#print axioms shared_of_rows
end Cyrilumi.Transfert
end

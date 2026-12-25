import CyrilumiBlocsLocaux

/-!
CYRILUMI · Identification des deux réalisations d'un bloc de formes
Cyril Szymanski avec ChatGPT et Codex. L'interface de comparaison est
inspirée des applications iCg, Θ et jR de CxPassSand.lean (Alpöge et
Claude, ab0b7522). Les égalités de comparaison restent des hypothèses.
-/

open NumberField Module Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Indef
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp)
open Cyrilumi.Cosets Cyrilumi.TypesLocaux
open scoped Matrix
noncomputable section
namespace Cyrilumi.BlocsEntiers

variable {K G V : Type} [Field K] [NumberField K] [StarRing K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] {d₀ d : ℕ}

inductive Shared (ρ : Representation K G V)
    (P₀ : Subgroup G) (ψ₀ : P₀ →* Kˣ) (P : Subgroup G) (ψ : P →* Kˣ)
    (J : (Fin d₀ → K) →ₗ[K] V) (I : (Fin d → K) →ₗ[K] V)
    (L₀ : Submodule (𝓞 K) (Fin d₀ → K)) (L : Submodule (𝓞 K) (Fin d → K)) : Prop where
  | of_rows {Pl W : Type} [AddCommGroup W] [Module K W]
      (B : BlockDat K G Pl) {v : InfinitePlace K} (hv : IsConjAt v)
      {s : ℕ} (hB : B.Ok s) {X : Finset (G → K)} (hX : ∀ χ ∈ X, IsAbsIrrChar χ)
      (Z : Submodule K B.S.Forms) (hZ : ∀ g, Z ≤ Z.comap (B.r g))
      (R₀ : Matrix (Fin d₀) (Fin (B.dZ ⟨X,P₀,ψ₀⟩ Z)) K)
      (R : Matrix (Fin d) (Fin (B.dZ ⟨X,P,ψ⟩ Z)) K)
      (src : L₀ ≤ matLat R₀ (B.abelian₂ ⟨X,P₀,ψ₀⟩ Z))
      (dst : matLat R (B.abelian₂ ⟨X,P,ψ⟩ Z) ≤ L)
      (u : V →ₗ[K] W) (hu : Function.Injective u) (j : B.S.Forms →ₗ[K] W)
      (left : ∀ g x, u (ρ g (J (R₀ *ᵥ x))) = j (B.r g (B.toF ⟨X,P₀,ψ₀⟩ Z x)))
      (right : ∀ y, u (I (R *ᵥ y)) = j (B.toF ⟨X,P,ψ⟩ Z y)) :
      Shared ρ P₀ ψ₀ P ψ J I L₀ L

variable {ρ : Representation K G V} {P₀ P : Subgroup G} {ψ₀ : P₀ →* Kˣ} {ψ : P →* Kˣ}
    {J : (Fin d₀ → K) →ₗ[K] V} {I : (Fin d → K) →ₗ[K] V}
    {L₀ : Submodule (𝓞 K) (Fin d₀ → K)} {L : Submodule (𝓞 K) (Fin d → K)}

theorem Shared.test (h : Shared ρ P₀ ψ₀ P ψ J I L₀ L)
    (g : G) (x : Fin d₀ → K) (hx : x ∈ L₀) :
    ∃ y ∈ L, I y = (width P P₀ g : K) • epOp ρ ⟨P,ψ⟩ (ρ g (J x)) := by
  cases h with
  | @of_rows Pl W add modW B v hv s hB X hX Z hZ R₀ R src dst u hu j left right =>
    letI : AddCommGroup W := add
    letI : Module K W := modW
    obtain ⟨z,hz,he⟩ := src hx
    change R₀ *ᵥ z = x at he
    subst x
    obtain ⟨w,hw,eq⟩ := block_transport B hv hB hX Z hZ P₀ ψ₀ P ψ g z hz
    refine ⟨R *ᵥ w, dst ⟨w,hw,rfl⟩, hu ?_⟩
    rw [right,eq]
    unfold epOp
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,
      ← Module.End.mul_apply, ← map_mul B.r, ← map_mul ρ, left]

section Pairs
variable {Bs : DefBase K} {Df Dt : DefSide Bs} {A : IndefData Df} {D : IndefData Dt}
    {J₀ : (Fin A.D → K) →ₗ[K] V} {J₁ : (Fin D.D → K) →ₗ[K] V}

theorem shared_pairs
    (hs : ∀ p ∈ pairs A D, Shared ρ P₀ ψ₀ P ψ J₀ J₁ (localLat A p.1) (localLat D p.2)) :
    ∀ p ∈ pairs A D, ∀ g : G, ∀ x ∈ localLat A p.1, ∃ y ∈ localLat D p.2,
      J₁ y = (width P P₀ g : K) • epOp ρ ⟨P,ψ⟩ (ρ g (J₀ x)) :=
  fun p hp => (hs p hp).test

theorem shared_diagonal (hm : ∀ w, A.μ w = D.μ w)
    (hs : ∀ t, (t,t) ∈ pairs A D → Shared ρ P₀ ψ₀ P ψ J₀ J₁ (localLat A t) (localLat D t)) :
    ∀ p ∈ pairs A D, Shared ρ P₀ ψ₀ P ψ J₀ J₁ (localLat A p.1) (localLat D p.2) := by
  classical
  intro p hp
  have he : p.1 = p.2 := by
    unfold pairs at hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · rfl
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
      exact hm w
  rcases p with ⟨r,t⟩
  change r = t at he
  subst t
  exact hs r hp

end Pairs
#print axioms Shared.test
#print axioms shared_pairs
#print axioms shared_diagonal
end Cyrilumi.BlocsEntiers
end

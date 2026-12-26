import CyrilumiRaccordClasses
import CyrilumiBlocCommun

/-!
CYRILUMI · Applications linéaires de transfert entre les réseaux recollés
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Objets IndefData et projecteurs de la formalisation Alpöge et Claude, ab0b7522.
La flèche sur le corps est définie par l'inverse de l'injection sur son image.
La preuve d'intégralité est indépendante du choix d'un antécédent.
-/

open Formalism.IndefR.LatticeTransfer Cyrilumi.Doubles
open NumberField Module Formalism.IndefR.TransferLatticeStatement
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp)
open Formalism.DivisionValues Formalism.L2.Indef
open Cyrilumi.Cosets Cyrilumi.TypesLocaux Cyrilumi.BlocsEntiers
open Cyrilumi.Cotes.Representations
noncomputable section
namespace Cyrilumi.Transfert

section General
variable {K V W Z : Type} [Field K] [NumberField K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

def inverseImage (I : W →ₗ[K] Z) (hi : Function.Injective I)
    (F : V →ₗ[K] Z) (sub : LinearMap.range F ≤ LinearMap.range I) : V →ₗ[K] W :=
  (LinearEquiv.ofInjective I hi).symm.toLinearMap.comp
    (F.codRestrict (LinearMap.range I) (fun x => sub ⟨x,rfl⟩))

omit [NumberField K] in
theorem inverseImage_spec (I : W →ₗ[K] Z) (hi : Function.Injective I)
    (F : V →ₗ[K] Z) (sub : LinearMap.range F ≤ LinearMap.range I) (x : V) :
    I (inverseImage I hi F sub x) = F x := by
  let z : LinearMap.range I := ⟨F x,sub ⟨x,rfl⟩⟩
  exact congrArg Subtype.val ((LinearEquiv.ofInjective I hi).apply_symm_apply z)

variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]

/-- Le morphisme sur le réseau est la restriction du morphisme sur le corps. -/
theorem restrict_integral (A : Submodule (𝓞 K) V) (B : Submodule (𝓞 K) W)
    (I : W →ₗ[K] Z) (hi : Function.Injective I)
    (F : V →ₗ[K] Z) (sub : LinearMap.range F ≤ LinearMap.range I)
    (h : ∀ x ∈ A, ∃ y ∈ B, I y = F x) :
    ∃! T : A →ₗ[𝓞 K] B, ∀ x : A, I (T x : W) = F x := by
  let f := inverseImage I hi F sub
  have hf : ∀ x, I (f x) = F x := inverseImage_spec I hi F sub
  have hmem (x : A) : f x ∈ B := by
    obtain ⟨y,hy,eq⟩ := h x x.property
    rw [hi ((hf x).trans eq.symm)]
    exact hy
  let T := ((f.restrictScalars (𝓞 K)).comp A.subtype).codRestrict B hmem
  refine ⟨T,fun x => hf x,?_⟩
  intro T' h'
  apply LinearMap.ext
  intro x
  exact Subtype.ext (hi ((h' x).trans (hf x).symm))

end General

variable {K Z G : Type} [Field K] [NumberField K] [StarRing K] [Group G] [Fintype G]
    [AddCommGroup Z] [Module K Z] {Bs : DefBase K} {Df Dt : DefSide Bs}

/-- Une application entière unique pour chaque translaté. Les bonnes
inclusions des réseaux locaux découlent du calcul sur les blocs. -/
theorem integral_of_blocks (ρ : Representation K G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* Kˣ) (H : Subgroup G) (χ : H →* Kˣ)
    (A : IndefData Df) (B : IndefData Dt) (ha : A.H0) (hb : B.H0)
    (hm : ∀ w, A.μ w = B.μ w)
    (J : (Fin A.D → K) →ₗ[K] Z) (I : (Fin B.D → K) →ₗ[K] Z)
    (hi : Function.Injective I) (hr : LinearMap.range (epOp ρ ⟨H,χ⟩) ≤ LinearMap.range I)
    (blocks : ∀ t, (t,t) ∈ pairs A B →
      Shared ρ H₀ χ₀ H χ J I (localLat A t) (localLat B t)) (g : G) :
    ∃! T : A.RR →ₗ[𝓞 K] B.RR, ∀ x : A.RR,
      I (T x : Fin B.D → K) = (width H H₀ g : K) • epOp ρ ⟨H,χ⟩ (ρ g (J x)) := by
  have up := shared_pairs (shared_diagonal (A := A) (D := B) hm blocks)
  obtain ⟨χ',eq⟩ := liftChar K H χ
  rw [Integral.epOp_eq_epP ρ H χ χ' eq] at up hr ⊢
  let F := (width H H₀ g : K) • ((epP H χ' ρ).comp ((ρ g).comp J))
  have sub : LinearMap.range F ≤ LinearMap.range I := by
    rintro _ ⟨x,rfl⟩
    exact hr (Submodule.smul_mem _ (width H H₀ g : K) (show epP H χ' ρ (ρ g (J x)) ∈
      LinearMap.range (epP H χ' ρ) from ⟨_,rfl⟩))
  exact restrict_integral A.RR B.RR I hi F sub (glued_classes ρ H₀ H χ' A B ha hb J I hi hr up g)

#print axioms inverseImage_spec
#print axioms restrict_integral
#print axioms integral_of_blocks
end Cyrilumi.Transfert
end

import CyrilumiLocal

/-!
CYRILUMI · 25 décembre 2026 · Construction de Rows par les matrices locales
Cyril Szymanski avec ChatGPT et Codex. L'énoncé se place avant l'assemblage
de la comparaison des degrés dans la preuve d'Alpöge et Claude. Il demande
les compatibilités des représentations et des matrices, les inclusions et
les moyennes locales. Il ne prouve pas l'existence de la famille.
-/

open Module NumberField IsDedekindDomain
open scoped Matrix
open Formalism.DivisionValues
open Formalism.HermitianLatticesTheory (majAt)
open Formalism.IndefR.TransferLatticeStatement
open Cyrilumi.QuotientHN (kFrame)

noncomputable section
namespace Cyrilumi.Blocs

variable {K V ι G S : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
    [Fintype ι] [DecidableEq ι] [Group G] [Fintype G] [Fintype S]
    {T : S → Type} [∀ s, AddCommGroup (T s)] [∀ s, Module K (T s)]
    [∀ s, FiniteDimensional K (T s)] {g d : ℕ}

set_option maxHeartbeats 8000000 in
theorem rows_of_glue
    (b : Basis ι K V) (X : InfinitePlace K → Matrix ι ι ℂ)
    (A : Submodule (𝓞 K) V)
    (Y : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ)
    (U : InfinitePlace K → Matrix (Fin g) (Fin g) ℂ)
    (τ : ∀ s, Representation K G (T s)) (ρ : Representation K G (Fin g → K))
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 K)ˣ) (H : Subgroup G) (χ : H →* (𝓞 K)ˣ)
    (J : V →ₗ[K] (Fin g → K)) (I : (Fin d → K) →ₗ[K] (Fin g → K))
    (p q : Place K → ℕ)
    (P : ∀ w, Matrix (Fin g) (Fin (p w)) K)
    (Q : ∀ w, Matrix (Fin d) (Fin (q w)) K)
    (M : ∀ w, Submodule (𝓞 K) (Fin (p w) → K))
    (L : ∀ w, Submodule (𝓞 K) (Fin (q w) → K))
    (Jt : ∀ w, Matrix (Fin (p w)) (Fin (q w)) K)
    (N : ℕ)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (hn : ∀ s, nS (τ s) H χ ≤ N)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep (Pi.basisFun K (Fin g)) U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (hr1 : LinearMap.range J ≤ LinearMap.range (epP H χ ρ))
    (hr0 : LinearMap.range (epP H₀ χ₀ ρ) ≤ LinearMap.range I)
    (hs1 : ∀ v x y, majAt b X v x y =
      majAt (Pi.basisFun K (Fin g)) (kFrame (fun _ => (Nat.card H:ℝ)) U) v (J x) (J y))
    (hs0 : ∀ v x y, majAt (Pi.basisFun K (Fin d)) Y v x y =
      majAt (Pi.basisFun K (Fin g)) (kFrame (fun _ => (Nat.card H₀:ℝ)) U) v (I x) (I y))
    (hsub : ∀ x ∈ A, J x ∈ glueLat (fun w => matLat (P w) (M w)))
    (hst : ∀ a : G, ∀ z ∈ glueLat (fun w => matLat (P w) (M w)),
      ρ a z ∈ glueLat (fun w => matLat (P w) (M w)))
    (hjt : ∀ w y, I (Q w *ᵥ y) = P w *ᵥ (Jt w *ᵥ y))
    (havg : ∀ w, ∀ t ∈ M w, ∃ y ∈ L w,
      (Nat.card H₀:K) • epP H₀ χ₀ ρ (P w *ᵥ t) = P w *ᵥ (Jt w *ᵥ y)) :
    Rows b X (Pi.basisFun K (Fin d)) Y A (glueLat (fun w => matLat (Q w) (L w)))
      N (Nat.card H₀) (Nat.card H) := by
  let Z := (Fin g → K)
  let u := Pi.basisFun K (Fin g)
  let c := Pi.basisFun K (Fin d)
  let main (w : Place K) := matLat (P w) (M w)
  let base (w : Place K) := matLat (Q w) (L w)
  have he1 := from_embedding b X u U hU J (Nat.card H) Nat.card_pos hs1
  have he0 := from_embedding c Y u U hU I (Nat.card H₀) Nat.card_pos hs0
  refine ⟨Z,G,Place K,S,Fin g,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    T,(fun _ => inferInstance),(fun _ => inferInstance),(fun _ => inferInstance),τ,ρ,H₀,χ₀,H,χ,u,U,J,I,
    allowed, (fun w => (main w : Set Z)), (fun w => (base w : Set (Fin d → K))),
    hτ,hm,hgood,hn,rfl,rfl,hU,hun,hj,hi,hr1,hr0,he1,he0,?_,?_,?_⟩
  · intro a x hx
    exact (glue_iff main _).mp (hst a _ (hsub x hx))
  · intro w
    exact avg_image (P w) (M w) (Q w) (L w) I (epP H₀ χ₀ ρ)
      (Jt w) (Nat.card H₀:K) (hjt w) (havg w)
  · intro y
    exact (glue_iff base y).mpr

#print axioms rows_of_glue
end Cyrilumi.Blocs
end

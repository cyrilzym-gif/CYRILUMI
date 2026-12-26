import CyrilumiLignesEntieres
import CyrilumiReserveBase

/-!
CYRILUMI · Du réseau des lignes au réseau cible de division
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
La réalisation géométrique est paramétrée par le groupe fini du paquet.
On utilise les notions d'Alpöge et Claude, ab0b7522. Les données métriques,
les multiplicités et les comparaisons de blocs sont des entrées explicites.
-/

open NumberField Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.HermitianLatticesTheory (majAt)
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations Cyrilumi.Cosets
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.TypesLocaux Cyrilumi.BlocsEntiers

noncomputable section
namespace Cyrilumi.Transfert
variable {D : D7} (S : SourceAt D) {Dt : DefSide S.bs}
  {Z ξ G : Type} [Group G] [Fintype G]
  [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
  [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]
  {E : Type} [Fintype E] {W : E → Type} [∀ s, AddCommGroup (W s)]
  [∀ s, Module D.what₂.LL (W s)] [∀ s, FiniteDimensional D.what₂.LL (W s)]

local notation "K₀" => D.what₂.LL

set_option maxHeartbeats 15000000 in
/-- La capacité Q peut varier avec le point. Un seul réseau de base est utilisé.
Les applications de transfert sont produites avec la preuve de ClassMaps. -/
theorem to_target
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ)
    (τ : ∀ s, Representation K₀ G (W s)) (ρ : Representation K₀ G Z)
    (H₀ : Subgroup G) (ψ₀ : H₀ →* K₀ˣ) (H : Subgroup G) (ψ : H →* K₀ˣ)
    (n Q : ℝ) (hn : 0 < n) (hd : 0 ≤ S.n.de) (hq : 3 * S.n.de * Q ≤ 1)
    (card : lam0 D = Real.log (Fintype.card G))
    (ht : IsGood τ) (hm : ∀ s, nOf (τ s) ⟨H₀,ψ₀⟩ = 1)
    (hnear : ∀ s, (1-S.n.de)*n ≤ (nOf (τ s) ⟨H,ψ⟩ : ℝ) ∧
                  (nOf (τ s) ⟨H,ψ⟩ : ℝ) ≤ (1+S.n.de)*n)
    (hgood : eGood τ ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin S.p.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨H₀,ψ₀⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin S.p.D)) S.p.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H₀ : ℝ)) U) v (J x) (J y))
    (R : IndefRows Dt) (φ : (Fin R.D → K₀) ≃ₗ[K₀] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 K₀)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → K₀) →ₗ[K₀] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨H,ψ⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H : ℝ)) U) v (J₁ x) (J₁ y))
    (mu : ∀ w, S.p.μ w = R.μ w)
    (blocks : ∀ t, (t,t) ∈ pairs S.p.toIndefData R.toIndefData →
      Shared ρ H₀ ψ₀ H ψ J J₁ (localLat S.p.toIndefData t) (localLat R.toIndefData t)) :
    ClassMaps D S.p Q (lam0 D) ∧
    ∀ g : G, ∃! T : S.p.RR →ₗ[𝓞 K₀] D.div.RR.L, ∀ x : S.p.RR,
      J₁ (φ.symm (T x : D.div.RR.V)) = (width H H₀ g : K₀) • epOp ρ ⟨H,ψ⟩ (ρ g (J x)) := by
  let I := J₁ ∘ₗ φ.symm.toLinearMap
  have hi : Function.Injective I := hj1.comp φ.symm.injective
  have hI (x : Fin R.D → K₀) : I (φ x) = J₁ x := by
    change J₁ (φ.symm (φ x)) = J₁ x
    rw [φ.symm_apply_apply]
  have hr : LinearMap.range I = LinearMap.range (epOp ρ ⟨H,ψ⟩) := by
    rw [← hr1]
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      exact ⟨φ.symm y,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨φ x,hI x⟩
  have lifted (g : G) : ∃! T : S.p.RR →ₗ[𝓞 K₀] D.div.RR.L, ∀ x : S.p.RR,
      I (T x : D.div.RR.V) = (width H H₀ g : K₀) • epOp ρ ⟨H,ψ⟩ (ρ g (J x)) := by
    obtain ⟨T,eq,_⟩ := integral_of_blocks ρ H₀ ψ₀ H ψ S.p.toIndefData R.toIndefData
      S.p.h0 R.h0 mu J J₁ hj1 hr1.ge blocks g
    let F := (width H H₀ g : K₀) • ((epOp ρ ⟨H,ψ⟩).comp ((ρ g).comp J))
    have sub : LinearMap.range F ≤ LinearMap.range I := by
      rintro _ ⟨x,rfl⟩
      exact hr.ge (Submodule.smul_mem _ (width H H₀ g : K₀)
        (show epOp ρ ⟨H,ψ⟩ (ρ g (J x)) ∈ LinearMap.range (epOp ρ ⟨H,ψ⟩) from ⟨_,rfl⟩))
    refine restrict_integral S.p.RR D.div.RR.L I hi F sub ?_
    intro x hx
    let y := T ⟨x,hx⟩
    refine ⟨φ y,?_,(hI y).trans (eq ⟨x,hx⟩)⟩
    rw [hlat]
    exact ⟨_,y.property,rfl⟩
  refine ⟨?_,lifted⟩
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ H₀ ψ₀
  obtain ⟨χ, hχ⟩ := liftChar K₀ H ψ
  rw [Integral.epOp_eq_epP ρ H₀ ψ₀ χ₀ hχ₀] at hr0
  rw [Integral.epOp_eq_epP ρ H ψ χ hχ] at hr lifted
  have hs0 := from_embedding (Pi.basisFun K₀ (Fin S.p.D)) S.p.XE u U hU J
    (Nat.card H₀) Nat.card_pos hm0
  have hs1 := from_embedding D.div.RR.b D.div.RR.X u U hU I (Nat.card H)
    Nat.card_pos (by
      intro v a b
      obtain ⟨x,rfl⟩ := φ.surjective a
      obtain ⟨y,rfl⟩ := φ.surjective b
      rw [hmetric,hI,hI,hm1])
  refine ClassMaps.of_maps u U τ ρ H₀ χ₀ H χ J I ht ?_ hgood n S.n.de hn hd ?_ hU hun
    hj hi hr0 hr hs0 hs1 ?_ card hq
  · intro s
    rw [← Integral.nOf_eq_nS (τ s) H₀ ψ₀ χ₀ hχ₀]
    exact hm s
  · intro s
    rw [← Integral.nOf_eq_nS (τ s) H ψ χ hχ]
    exact hnear s
  · intro g x hx
    obtain ⟨T,eq,_⟩ := lifted g
    exact ⟨_,(T ⟨x,hx⟩).property,eq ⟨x,hx⟩⟩

#print axioms to_target
end Cyrilumi.Transfert
end

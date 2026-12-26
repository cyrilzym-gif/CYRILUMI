import CyrilumiBornesDuPaquet
import CyrilumiUneBase

/-!
CYRILUMI · Géométrie et bornes sur un seul réseau source
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les données sont typées au même point D et sur la même base S.
Les comparaisons portent sur des matrices avant tout transfert.
Données arithmétiques de référence, Alpöge et Claude, ab0b7522.
-/

open NumberField Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.HermitianLatticesTheory (majAt)
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations Cyrilumi.Cosets
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.TypesLocaux Cyrilumi.BlocsEntiers

open Formalism.L2.DIV Cyrilumi.Portee Cyrilumi.Paliers
open Formalism.MainNotions.PrimeDegreeVariant (frg)
open scoped Matrix

noncomputable section
namespace Cyrilumi.Transfert
section Blocks
variable {K G V : Type} [Field K] [NumberField K] [StarRing K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] {d₀ d : ℕ}


inductive Linked
    (ρ : Representation K G V)
    (P₀ : Subgroup G) (ψ₀ : P₀ →* Kˣ) (P : Subgroup G) (ψ : P →* Kˣ)
    (J : (Fin d₀ → K) →ₗ[K] V) (I : (Fin d → K) →ₗ[K] V)
    : Submodule (𝓞 K) (Fin d₀ → K) → Submodule (𝓞 K) (Fin d → K) → Prop where
  | via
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
    Linked ρ P₀ ψ₀ P ψ J I (matLat R₀ (B.abelian₂ ⟨X,P₀,ψ₀⟩ Z))
      (matLat R (B.abelian₂ ⟨X,P,ψ⟩ Z))

theorem Linked.shared
    {ρ : Representation K G V}
    {P₀ : Subgroup G} {ψ₀ : P₀ →* Kˣ} {P : Subgroup G} {ψ : P →* Kˣ}
    {J : (Fin d₀ → K) →ₗ[K] V} {I : (Fin d → K) →ₗ[K] V}
    {L₀ : Submodule (𝓞 K) (Fin d₀ → K)} {L : Submodule (𝓞 K) (Fin d → K)}
    (h : Linked ρ P₀ ψ₀ P ψ J I L₀ L) : Shared ρ P₀ ψ₀ P ψ J I L₀ L := by
  cases h with
  | via B hv hB hX Z hZ R₀ R σ u hu j a cg rg t₀ t₁ k l r l' r' act eq =>
    exact shared_of_rows ρ P₀ ψ₀ P ψ J I B hv hB hX Z hZ R₀ R σ u hu j a cg rg t₀ t₁
      k l r l' r' act eq
end Blocks

variable {D : D7} {S : SourceAt D} {L : SizeData₂ D} {C e : ℝ}

/-- Les données des niveaux sont indépendantes de la capacité à tester. -/
inductive Presentation (S : SourceAt D) : Prop where
  | given
    {Dt : DefSide S.bs}
  {Z ξ G : Type} [Group G] [Fintype G]
  [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
  [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]
  {E : Type} [Fintype E] {W : E → Type} [∀ s, AddCommGroup (W s)]
  [∀ s, Module D.what₂.LL (W s)] [∀ s, FiniteDimensional D.what₂.LL (W s)]
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    (τ : ∀ s, Representation D.what₂.LL G (W s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (ψ₀ : H₀ →* D.what₂.LLˣ) (H : Subgroup G) (ψ : H →* D.what₂.LLˣ)
    (n : ℝ) (hn : 0 < n)
    (card : lam0 D = Real.log (Fintype.card G))
    (ht : IsGood τ) (hm : ∀ s, nOf (τ s) ⟨H₀,ψ₀⟩ = 1)
    (hnear : ∀ s, (1-S.n.de)*n ≤ (nOf (τ s) ⟨H,ψ⟩ : ℝ) ∧
                  (nOf (τ s) ⟨H,ψ⟩ : ℝ) ≤ (1+S.n.de)*n)
    (hgood : eGood τ ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin S.p.D → D.what₂.LL) →ₗ[D.what₂.LL] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨H₀,ψ₀⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun D.what₂.LL (Fin S.p.D)) S.p.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H₀ : ℝ)) U) v (J x) (J y))
    (R : IndefRows Dt) (φ : (Fin R.D → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 D.what₂.LL)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun D.what₂.LL (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → D.what₂.LL) →ₗ[D.what₂.LL] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨H,ψ⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun D.what₂.LL (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card H : ℝ)) U) v (J₁ x) (J₁ y))
    (mu : ∀ w, S.p.μ w = R.μ w)
    (blocks : ∀ t, (t,t) ∈ pairs S.p.toIndefData R.toIndefData →
      Linked ρ H₀ ψ₀ H ψ J J₁ (localLat S.p.toIndefData t) (localLat R.toIndefData t)) :
      Presentation S

set_option maxHeartbeats 15000000 in
theorem Presentation.maps (h : Presentation S) (Q : ℝ)
    (hd : 0 ≤ S.n.de) (hq : 3 * S.n.de * Q ≤ 1) :
    ClassMaps D S.p Q (lam0 D) := by
  cases h with
  | given u U τ ρ H₀ ψ₀ H ψ n hn card ht hm hnear hgood hU hun J hj hr0 hm0 R φ hlat
          hmetric J₁ hj1 hr1 hm1 mu blocks =>
    exact (to_target S u U τ ρ H₀ ψ₀ H ψ n Q hn hd hq card ht hm hnear hgood
      hU hun J hj hr0 hm0 R φ hlat hmetric J₁ hj1 hr1 hm1 mu
      (fun t ht => (blocks t ht).shared)).1

theorem same_source (p : Packet L S C e) (h : Presentation S) (hr : D.RRFull) :
    ClassMaps D S.p p.Q (lam0 D) ∧ jointCost S.p (atBase S) = S.p.muCC ∧
    atBase S + jointCost S.p (atBase S) + 28 * lam0 D ≤ p.Q ∧
    (∀ u, jointCost S.p (atBase S) + 1 + 28 * lam0 D ≤ limitAt L C e u) ∧
    PassageAt D (atBase S) (lam0 D) (S.p.muCC + 1 + lam0 D) ∧
    ∀ u, S.p.muCC + 1 + lam0 D ≤ limitAt L C e u := by
  have maps := h.maps p.Q p.nonneg p.small
  obtain ⟨eq,hq,hp⟩ := point_bounds p
  exact ⟨maps,eq,hq,hp,point_passage p hr maps⟩

theorem Packet.base_input (p : Packet L S C e) :
    BaseInput L S (atBase S) C e := by
  refine ⟨p.fun0,meanLog S.p.κ,phi S,p.fo,fun u => ?_⟩
  let r := p.rows u
  refine ⟨r.c,r.m,r.l,r.h,r.mainTerm,
    r.El3 + r.LG + (∑ j, (S.n.E1 j + r.E2 j)) + r.E3,r.err,r.rhs,
    r.const28,r.m1,p.la.ge.trans r.group,r.tie,?_,r.error,r.div,r.bound⟩
  have hb := dual_from_places p.wf r.toPlaces
  unfold budget at hb
  linarith only [hb,r.main]

theorem standard_capacity (p : Packet L S C e) (h : Presentation S)
    (hg : SizeG L) (hd : S.n.de = 8 * frg D) :
    S.df.WF ∧ ClassMaps D S.p (3 * L.sc.b ^ 8) (lam0 D) ∧ BaseInput L S (atBase S) C e := by
  have hb := (scale_and_levels D (capacity_one L) (prime_budget_of_sizeG hg le_rfl)).2.2
  rw [← hd] at hb
  exact ⟨p.wf,h.maps _ p.nonneg hb,p.base_input⟩

#print axioms Linked.shared
#print axioms Presentation.maps
#print axioms same_source
#print axioms Packet.base_input
#print axioms standard_capacity
end Cyrilumi.Transfert
end

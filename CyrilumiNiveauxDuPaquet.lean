import CyrilumiPaquetCommun

/-!
CYRILUMI · Des niveaux arithmétiques au transfert entier
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On déduit la condition sur les niveaux du budget de dispersion.
Les données des représentations et des lignes restent des entrées.
Référence des types et des lemmes de niveaux, Alpöge et Claude, ab0b7522.
-/
open Cyrilumi.Cosets
noncomputable section
namespace Cyrilumi.Transfert
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open NumberField
open Formalism.HermitianLatticesTheory (normAt)
open Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.PrimeDegreeVariant (Prov GoodSet adm3_alt LocalMultiplicityFactor
  LevelRatioBound latticeChain_succ_of_partial frg nbar nbar_pos card_tie)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.HermitianLatticesTheory (majAt)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.Blocs Cyrilumi.QuotientHN
open scoped Matrix

open Cyrilumi.TypesLocaux Cyrilumi.Doubles


open Cyrilumi.BlocsEntiers Cyrilumi.Portee


variable {D : D7} {S : SourceAt D} {L : SizeData₂ D} {C e : ℝ}

theorem prime_iff (D : D7) (q : ℝ) :
    3 * (8 * frg D) * q ≤ 1 ↔
      24 * (D.R.f : ℝ) * D.R.r * q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
    exact_mod_cast (lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos)
  have he : 3 * (8 * frg D) * q =
      24 * (D.R.f : ℝ) * D.R.r * q / ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
    unfold frg
    ring
  rw [he, div_le_iff₀ hp, one_mul]

theorem Packet.levels (p : Packet L S C e) (hd : S.n.de = 8 * frg D) :
    LevelRatioBound D := by
  have h := p.small
  rw [hd] at h
  exact (scale_and_levels D p.one ((prime_iff D p.Q).mp h)).1

attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype
local notation "K₀" => D.what₂.LL
local notation "G₀" => G0g D.nd

/-- Les hypothèses portent sur les niveaux et les réalisations linéaires.
Aucun encadrement global de multiplicité ni rapport de niveaux n'est demandé ici. -/
inductive ArithmeticRows (S : SourceAt D) : Prop where
  | ofLevels
    {X : BaseLevelRowSide D} (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    {Dt : DefSide S.bs}
    {Z ξ : Type} [AddCommGroup Z] [Module K₀ Z] [Module (𝓞 K₀) Z]
    [IsScalarTower (𝓞 K₀) K₀ Z] [Fintype ξ] [DecidableEq ξ]
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ)
    (ρ : Representation K₀ G₀ Z) (hgood : eGood Y.T.tau ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (J : (Fin S.p.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨Y.P0.H, Y.P0.chi⟩))
    (hm0 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin S.p.D)) S.p.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.P0.H : ℝ)) U) v (J x) (J y))
    (R : IndefRows Dt) (φ : (Fin R.D → K₀) ≃ₗ[K₀] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 K₀)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → K₀) →ₗ[K₀] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.Ps.H : ℝ)) U) v (J₁ x) (J₁ y))

    (level : LevelLink S.p.toIndefData R.toIndefData)
    (blocks : ∀ a, (a,a) ∈ pairs S.p.toIndefData R.toIndefData →
      Linked ρ Y.P0.H Y.P0.chi Y.Ps.H Y.Ps.chi J J₁
        (localLat S.p.toIndefData a) (localLat R.toIndefData a)) :
    ArithmeticRows S

set_option maxHeartbeats 16000000 in
theorem ArithmeticRows.presentation (a : ArithmeticRows S) (p : Packet L S C e)
    (hd : S.n.de = 8 * frg D) : Presentation S := by
  cases a with
  | ofLevels Y labs fac u U ρ good hu hun J hj hr0 hm0 R φ hlat hmetric J₁ hj1 hr1 hm1 level blocks =>
    obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
    obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
    obtain ⟨hm, hnear⟩ := multiplicities Y labs fac (p.levels hd) χ₀ χ hχ₀ hχ
    have card : lam0 D = Real.log (Fintype.card G₀) := by rw [lam0, card_tie]
    refine Presentation.given u U Y.T.tau ρ Y.P0.H Y.P0.chi Y.Ps.H Y.Ps.chi
      (nbar D) (nbar_pos D) card (good_of_set Y.T) ?_ ?_ good hu hun J hj hr0 hm0 R φ
      hlat hmetric J₁ hj1 hr1 hm1 (fun w => congrFun level.1 w) blocks
    · intro s
      rw [Integral.nOf_eq_nS (Y.T.tau s) Y.P0.H Y.P0.chi χ₀ hχ₀]
      exact hm s
    · intro s
      rw [hd,Integral.nOf_eq_nS (Y.T.tau s) Y.Ps.H Y.Ps.chi χ hχ]
      exact hnear s

open Formalism.MainNotions.Lnk
variable {eps : ℝ}

def RowsOn (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∃ S : SourceAt (Fm.D x i),
    Nonempty (Packet (Fm.L x i) S C e) ∧ ArithmeticRows S ∧
    atBase S = baseCut Fm x i A ∧ S.n.de = 8 * frg (Fm.D x i)

theorem RowsOn.constructed {Fm : FamP eps} {A : ℝ} (h : RowsOn Fm A e) :
    ConstructedOn Fm A e := by
  obtain ⟨c,b,hb⟩ := h
  refine ⟨c,b,fun x hx i => ?_⟩
  obtain ⟨S,⟨p⟩,rows,eq,hd⟩ := hb x hx i
  exact ⟨S,⟨p⟩,rows.presentation p hd,eq,hd⟩


/-- Critère exact pour l'existence d'une capacité respectant un plancher réel. -/
theorem room_iff (D : D7) (B : ℝ) :
    (∃ q : ℝ, 1 ≤ q ∧ B ≤ q ∧ 3 * (8 * frg D) * q ≤ 1) ↔
      24 * (D.R.f : ℝ) * D.R.r * max 1 B ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  constructor
  · rintro ⟨q,hq,hb,hs⟩
    exact (mul_le_mul_of_nonneg_left (max_le hq hb) (by positivity :
      0 ≤ 24 * (D.R.f : ℝ) * D.R.r)).trans ((prime_iff D q).mp hs)
  · intro h
    exact ⟨max 1 B,le_max_left _ _,le_max_right _ _,(prime_iff D _).mpr h⟩

def floorAt (S : SourceAt D) (r : Places S) : ℝ :=
  budget r + S.n.hh + 28 * S.n.la

/-- La capacité choisie est la plus petite compatible avec la réserve des places.
Elle n'est pas nécessairement optimale pour le coût réel de la base. -/
def packetAtFloor (wf : S.df.WF) (la : S.n.la = lam0 D) (fo : 2 * phi S = L.Fo)
    (fun0 : S.p.toIndefData.FUN S.n) (hd : S.n.de = 8 * frg D)
    (rows : ∀ u, WordData L S C e u)
    (test : 24 * (D.R.f : ℝ) * D.R.r * max 1 (floorAt S (rows D.u₀).toPlaces) ≤
      ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ)) : Packet L S C e where
  wf := wf
  la := la
  fo := fo
  fun0 := fun0
  rows := rows
  Q := max 1 (floorAt S (rows D.u₀).toPlaces)
  one := le_max_left _ _
  nonneg := by
    rw [hd]
    exact (scale_and_levels D (le_max_left 1 _) test).2.1
  small := by
    rw [hd]
    exact (prime_iff D _).mpr test
  room := le_max_right _ _

theorem Packet.floor_test (p : Packet L S C e) (hd : S.n.de = 8 * frg D) :
    24 * (D.R.f : ℝ) * D.R.r * max 1 (floorAt S (p.rows D.u₀).toPlaces) ≤
      ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
  have hs := p.small
  rw [hd] at hs
  exact (room_iff D _).mp ⟨p.Q,p.one,p.room,hs⟩

open Formalism Cyrilumi.Cadre

theorem stable_rows (𝒟 : FamClass) (A : ℝ → List ℝ → ℝ) (e : ℝ)
    (h : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun {eps} Fm _ =>
      Cyrilumi.Cadre.MassInputs Fm → CountF Fm → PiecesOn Fm e → RowsOn Fm (A eps Fm.cOut) e) :
    Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun {eps} Fm _ =>
      Cyrilumi.Cadre.MassInputs Fm → CountF Fm → PiecesOn Fm e → ConstructedOn Fm (A eps Fm.cOut) e :=
  h.imp fun _ _ _ h' m c s => (h' m c s).constructed

#print axioms room_iff
#print axioms packetAtFloor
#print axioms Packet.floor_test
#print axioms stable_rows

#print axioms prime_iff
#print axioms Packet.levels
#print axioms ArithmeticRows.presentation
#print axioms RowsOn.constructed
end Cyrilumi.Transfert
end

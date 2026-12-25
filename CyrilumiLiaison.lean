import CyrilumiPresqueConstant
import CyrilumiPortee
import CyrilumiMots

/-!
CYRILUMI · Des deux niveaux au test de division sur D7
Cyril Szymanski avec ChatGPT et Codex. Les données de représentation
et les paramètres de taille proviennent de la formalisation Alpöge et
Claude, ab0b7522. Les données de la base et la comparaison avec les
seconds membres de division sont des entrées explicites.
-/
open Finset NumberField Module Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.HermitianLatticesTheory (normAt realize)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Cyrilumi.QuotientHN Cyrilumi.Paliers Cyrilumi.Portee
noncomputable section
namespace Cyrilumi.Blocs

def PassageAt (D : D7) (t H p : ℝ) : Prop :=
  D.div.RR.muDual + avgExcess (realize D.div.RR.b D.div.RR.X) D.div.RR.L
    (slopeNormalisingConstant D.what₂.LL) (t-H) ≤ p

section Representation
variable (D : D7) {V Z G : Type}
    [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL V]
    [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Group G] [Fintype G]
    {ι ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
    (b : Basis ι D.what₂.LL V) (X : InfinitePlace D.what₂.LL → Matrix ι ι ℂ)
    (u : Basis ξ D.what₂.LL Z) (U : InfinitePlace D.what₂.LL → Matrix ξ ξ ℂ)
    {S : Type} [Fintype S] {T : S → Type} [∀ s, AddCommGroup (T s)]
    [∀ s, Module D.what₂.LL (T s)] [∀ s, FiniteDimensional D.what₂.LL (T s)]

set_option maxHeartbeats 8000000 in
theorem passage_at
    (A : Submodule (𝓞 D.what₂.LL) V) (M : Submodule (𝓞 D.what₂.LL) Z)
    (hX : ∀ v, IsUnit (X v).det) (hA : A.FG)
    (hsp : Submodule.span D.what₂.LL (A : Set V) = ⊤)
    (hRR : D.RRFull)
    (hr : 0 < rDim (realize b X) A)
    (hs : 0 < rDim (realize D.div.RR.b D.div.RR.X) D.div.RR.L)
    (τ : ∀ s, Representation D.what₂.LL G (T s)) (ρ : Representation D.what₂.LL G Z)
    (H₀ : Subgroup G) (χ₀ : H₀ →* (𝓞 D.what₂.LL)ˣ) (H : Subgroup G) (χ : H →* (𝓞 D.what₂.LL)ˣ)
    (J : V →ₗ[D.what₂.LL] Z) (I : D.div.RR.V →ₗ[D.what₂.LL] Z) (r₁ : ℕ) (hr1 : 0 < r₁)
    (hτ : IsGood τ) (hm : M1 τ H₀ χ₀) (hgood : eGood τ ρ = LinearMap.id)
    (n δ : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ δ) (hd3 : δ ≤ 1/3)
    (hnear : ∀ s, (1-δ)*n ≤ (nS (τ s) H χ : ℝ) ∧ (nS (τ s) H χ : ℝ) ≤ (1+δ)*n)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hj : Function.Injective J) (hi : Function.Injective I)
    (h0 : LinearMap.range J = LinearMap.range (epP H₀ χ₀ ρ))
    (h1 : LinearMap.range I = LinearMap.range (epP H χ ρ))
    (hs0 : ∀ v x, normAt u U v (J x) ^ 2 = (Nat.card H₀:ℝ) * normAt b X v x ^ 2)
    (hs1 : ∀ v y, normAt u U v (I y) ^ 2 = (Nat.card H:ℝ) * normAt D.div.RR.b D.div.RR.X v y ^ 2)
    (hsub0 : ∀ x ∈ A, J x ∈ M)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (hidx1 : ∀ z ∈ M, z ∈ LinearMap.range (epP H χ ρ) → ∃ y ∈ D.div.RR.L, I y = (r₁:D.what₂.LL) • z)
    (t Q : ℝ)
    (hq : t + muDef b.dualBasis (dualFrame X) (dualLat A) ≤ Q)
    (Λ : ℝ) (hh : indexHeight (Nat.card H) (Nat.card H₀) r₁ ≤ 4*Λ)
    (hdq : 3*δ*Q ≤ 1)
    (he : (1+3*δ)*avgExcess (realize b X) A (slopeNormalisingConstant D.what₂.LL) t ≤ 24*Λ) :
    PassageAt D t (indexHeight (Nat.card H) (Nat.card H₀) r₁)
      (muDef b.dualBasis (dualFrame X) (dualLat A) + 1 + 28*Λ) := by
  have hp := almost_constant b X D.div.RR.b D.div.RR.X u U A D.div.RR.L M
    hX D.div_good.1 hA hRR.1 hsp hRR.2 hr hs τ ρ H₀ χ₀ H χ J I r₁ hr1
    hτ hm hgood n δ hn hd hd3 hnear hU hun hj hi h0 h1 hs0 hs1 hsub0 hst hidx1 t Q hq
  unfold PassageAt
  refine le_trans hp ?_
  linarith only [hh, hdq, he]
end Representation

/-- Forme scalaire de RecNums.divIneq (DivisionHeightBoundStatement,
lignes 131 à 134). w est la somme pondérée et e le plafond de l'erreur.
L'application au maximum est indépendante des pentes du réseau de lignes. -/
def DivisionRule (w e L h rhs : ℝ) : Prop :=
  ∀ c v f a b : ℝ, c ≤ v + a → v ≤ w + 2*f + b → a ≤ L → b ≤ e →
    c + h - 2*f ≤ rhs

theorem rule_iff (w e L h rhs : ℝ) :
    DivisionRule w e L h rhs ↔ w + e + L + h ≤ rhs := by
  constructor
  · intro rule
    have hh := rule (w+e+L) (w+e) 0 L e le_rfl (by linarith) le_rfl le_rfl
    linarith only [hh]
  · intro top c v f a b hc hv ha hb
    linarith only [top,hc,hv,ha,hb]

/-- Somme finale de IndefSide.boundsMu, two_sumTw_eq_Fo, L3main et errB.
La pente μ est celle du dual de la base. La somme locale vaut Fo/2. -/
theorem base_of_parts {μ κ L₃ F₀ LG E E₃ Fo w Eaux err : ℝ}
    (bounds : μ ≤ κ + L₃ + 2*F₀ + LG + E + E₃)
    (tie : 2*F₀ = Fo) (main : L₃ ≤ w + Eaux)
    (errors : Eaux + LG + E + E₃ ≤ err) :
    μ - κ ≤ w + Fo + err := by
  linarith only [bounds,tie,main,errors]

/-- Le plafond p ne dépend pas du mot. Les cinq autres paramètres du
calcul et les majorations sur la base peuvent varier d'un mot à l'autre. -/
theorem limit_of_record {w e h rhs κ Fo C m lam Λ μ r : ℝ}
    (rule : DivisionRule w e (1+C*(m*lam)) h rhs)
    (base : μ-κ ≤ w + Fo + e)
    (hC : 28 ≤ C) (hm : 1 ≤ m) (hl : 0 ≤ lam) (hΛ : Λ ≤ lam)
    (hr : rhs ≤ r) :
    μ + 1 + 28*Λ ≤ r - (h-κ) + Fo := by
  have ht := (rule_iff _ _ _ _ _).mp rule
  have ha : lam ≤ m*lam := le_mul_of_one_le_left hl hm
  have hb : 28*(m*lam) ≤ C*(m*lam) := mul_le_mul_of_nonneg_right hC (hl.trans ha)
  linarith only [ht,base,hΛ,ha,hb,hr]

/-- Cette déduction reste valable en dehors de la fenêtre spectrale. -/
theorem ordinary_of_passage (D : D7) (hRR : D.RRFull)
    {p H t : ℝ} (pass : PassageAt D t H p) : D.div.RR.muDual ≤ p := by
  have hA := (place_lattice_structure _ _ _ D.div.RR.b D.div.RR.X
    D.div_good.1 D.div.RR.L hRR.1).1
  unfold PassageAt at pass
  exact le_trans (le_add_of_nonneg_right
    (excess_nonneg _ _ hA (slopeNormalisingConstant D.what₂.LL) (t-H))) pass

theorem step_of_passage (D : D7) (hRR : D.RRFull) (limits : D.what₂.Word → ℝ)
    {p H t r : ℝ} (pass : PassageAt D t H p) (hlim : ∀ j, p ≤ limits j)
    (i : D.what₂.Word) (hreach : sourceValue D i-r ≤ H-t) :
    StepCheck D limits r := by
  apply (step_check_iff D limits r hRR).mpr
  refine ⟨H-t, ⟨i, by linarith only [hreach]⟩, ?_⟩
  intro j
  rw [Cyrilumi.Paliers.cost_eq D hRR, show (0:ℝ)-(H-t) = t-H by ring]
  exact le_trans pass (hlim j)

theorem step_at_word {eps : ℝ} (Fm : FamP eps) {x : ℝ} (hx1 : Fm.x1 < x)
    (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word)
    {C H Eb Ec A CH : ℝ}
    (hx : 5 ≤ x) (hc : C ≤ x) (hh : 0 ≤ H)
    (he : exponent Eb Ec A Fm.Ct + 1 ≤ CH)
    (hn : SlopesN_at (Fm.L x i) C) (hl : Lat_at (Fm.D x i))
    (hb : (((Fm.D x i).fm u).lat 0).muMax ≤ x ^ Eb * (Fm.L x i).sc.b)
    (hg : (Fm.L x i).Ga + (Fm.L x i).Fo - (Fm.L x i).Ee u ≤ x ^ Ec * (Fm.L x i).sc.b)
    (hd : -(DV.hExpl6 (Fm.D x i) (Fm.L x i) (Fm.X x i) Fm.Csz u +
        DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))) ≤
      x ^ (9 * (max Fm.Ct 5 + 3) + 1) * (Fm.L x i).sc.b)
    (hRR : (Fm.D x i).RRFull)
    (p : ℝ) (limits : (Fm.D x i).what₂.Word → ℝ)
    (pass : PassageAt (Fm.D x i) (x ^ A * (Fm.L x i).sc.b -
        DV.meanE (Fm.D x i) (fun e => Real.log ((Fm.X x i).kapR e))) H p)
    (hlim : ∀ j, p ≤ limits j) :
    StepCheck (Fm.D x i) limits (x ^ CH * (Fm.L x i).sc.b) := by
  apply step_of_passage _ hRR limits pass hlim u
  exact at_word Fm hx1 i u hx hc hh he hn hl le_rfl hb hg hd

#print axioms passage_at
#print axioms rule_iff
#print axioms base_of_parts
#print axioms limit_of_record
#print axioms ordinary_of_passage
#print axioms step_of_passage
#print axioms step_at_word
end Cyrilumi.Blocs
end

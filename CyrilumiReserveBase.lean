import CyrilumiPrixSansExces
import CyrilumiFenetresCommunes

/-!
CYRILUMI · Réserver la marge de passage dans le calcul de la base
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On isole la partie numérique de RecNums.divIneq (DivisionHeightBoundStatement,
131–134), ConstantGeTwentyEight (211–245) et RecBridge (626–629),
formalisation Alpöge et Claude, ab0b7522. Les données de cette interface
doivent encore être reliées aux objets de la construction.
-/
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers

noncomputable section
namespace Cyrilumi.Cotes.Representations
variable {eps : ℝ} {D : D7} {L : SizeData₂ D}

/-- On conserve la liberté de choisir le premier argument de l'inégalité
de division. Le nombre B désigne le terme principal avant les erreurs. -/
def RecStep (L : SizeData₂ D) (u : D.what₂.Word) (μ κ F C e : ℝ) : Prop :=
  ∃ c m l h B E Emax rhs : ℝ,
    28 ≤ c ∧ 1 ≤ m ∧ lam0 D ≤ l ∧ h - κ = D.div.h u ∧
    μ - κ ≤ B + 2 * F + E ∧ E ≤ Emax ∧
    (∀ v v₀ f p a : ℝ, v ≤ v₀ + p → v₀ ≤ B + 2 * f + a →
      p ≤ 1 + c * (m * l) → a ≤ Emax → v + h - 2 * f ≤ rhs) ∧
    rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
      C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps)

theorem reserve28 {u : D.what₂.Word} {μ κ F C e : ℝ}
    (tie : 2 * F = L.Fo) (step : RecStep L u μ κ F C e) :
    μ + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  obtain ⟨c,m,l,h,B,E,Emax,r,hc,hm,hl,hh,hB,hE,div,hr⟩ := step
  have h0 : 0 ≤ lam0 D := Real.log_natCast_nonneg _
  have hml : lam0 D ≤ m * l :=
    hl.trans (le_mul_of_one_le_left (h0.trans hl) hm)
  have hcml : 28 * lam0 D ≤ c * (m * l) :=
    mul_le_mul hc hml h0 (by linarith only [hc])
  have hdiv := div (μ - κ + (1 + c * (m * l))) (μ - κ) F (1 + c * (m * l)) E
    le_rfl hB le_rfl hE
  unfold limitAt
  linarith only [tie,hh,hcml,hdiv,hr]

def BaseInput (L : SizeData₂ D) (S : SourceAt D) (t C e : ℝ) : Prop :=
  S.p.muMaxRR ≤ t ∧ ∃ κ F : ℝ, 2 * F = L.Fo ∧
    ∀ u, RecStep L u S.p.muCC κ F C e

theorem cell_of_input {S : SourceAt D} {t C e : ℝ} (h : BaseInput L S t C e) :
    BaseCell L S t C e := by
  obtain ⟨hm,κ,F,tie,hu⟩ := h
  refine ⟨hm,fun u => ?_⟩
  have h0 : 0 ≤ lam0 D := Real.log_natCast_nonneg _
  linarith only [reserve28 tie (hu u),h0]

theorem full_price_of_input {S : SourceAt D} {t C e : ℝ} (wf : S.df.WF)
    (h : BaseInput L S t C e) (u : D.what₂.Word) :
    jointCost S.p t + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  obtain ⟨hm,κ,F,tie,hu⟩ := h
  rw [(no_loss_iff S wf t).mpr hm]
  exact reserve28 tie (hu u)

theorem prices_from_inputs (R : Rule) (Fm : FamP eps) (A e : ℝ)
    (h : ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∀ S, Admitted R (Fm.L x i) S →
      BaseInput (Fm.L x i) S (baseCut Fm x i A) C e) :
    PricesOn R Fm A e := by
  obtain ⟨C,x₀,hc⟩ := h
  exact prices_from_cells R Fm A e ⟨C,x₀,fun x hx i S hs => cell_of_input (hc x hx i S hs)⟩

/-- La construction de référence doit encore fournir les applications
de transfert et les données numériques pour la règle R. Les six clauses
de division se déduiront de LinkDIV. -/
def InputsOn (R : Rule) (Fm : FamP eps) (A : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
    (∃ S, Admitted R (Fm.L x i) S) ∧
    ∀ S, Admitted R (Fm.L x i) S → BaseInput (Fm.L x i) S (baseCut Fm x i A) C 2

theorem maps_prices (R : Rule) (Fm : FamP eps) {A H : ℝ}
    (hd : LinkDIV Fm 2 H) (h : InputsOn R Fm A) :
    MapsOn R Fm 2 ∧ PricesOn R Fm A 2 := by
  obtain ⟨C,x₀,hc⟩ := h
  obtain ⟨c,b,hb⟩ := hd
  refine ⟨⟨c,max b x₀,fun x hx i => ?_⟩,
    prices_from_inputs R Fm A 2 ⟨C,x₀,fun x hx i => (hc x hx i).2⟩⟩
  obtain ⟨a,_,d,f,g,k,_,r,_⟩ := hb x (le_of_max_le_left hx) i
  exact ⟨⟨a,d,f,g,k,r⟩,(hc x (le_of_max_le_right hx) i).1⟩

open Formalism Formalism.HC Cyrilumi.Selection Cyrilumi.Cadre Cyrilumi.PhaseV
open UpperTheory.Top

theorem windows_with_base (ψ : PChar) (R : Rule) (A : ℝ → List ℝ → ℝ)
    (sel : Selected (fun {eps} Fm =>
      (CharacterClass ψ Fm ∧ InputsOn R Fm (A eps Fm.cOut)) ∧ MassInputs Fm)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps ≤ δ → ∀ K : TransportedAlt,
      ∃ (Fm : FamP eps) (H C₃ C₄ C : ℝ), CharacterClass ψ Fm ∧ Fm.Large K H ∧
        0 < H ∧ ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧
        LevelPairFCyrilumi Fm ∧ DivisionCredit Fm 2 H ∧ FixedDivision Fm 2 H ∧
        MapsOn R Fm 2 ∧ PricesOn R Fm (A eps Fm.cOut) 2 ∧
        ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ 4 ≤ Y ∧ 2 * Y ≤ Y ^ (3/2 : ℝ) ∧
          ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3/2 : ℝ) → x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) ∧
            ∀ i : Fm.Ix x, AtPoint Fm H C₃ C₄ x i ∧
              Aligned (Fm.L x i) (baseCut Fm x i (A eps Fm.cOut)) C 2 := by
  obtain ⟨_,δ,hδ,chooseF⟩ := retain_volume
    (fun {eps} Fm => CharacterClass ψ Fm ∧ InputsOn R Fm (A eps Fm.cOut)) sel
  refine ⟨δ,hδ,?_⟩
  intro eps he hs K
  obtain ⟨Fm,H,_,⟨⟨hc,inputs⟩,⟨b,hb⟩,_⟩,hk,hH,ch,tu,dg,hd,_,_,pair,cr,fix,C,C',a,_,ha⟩ :=
    chooseF eps he hs K
  obtain ⟨hm,hp⟩ := maps_prices R Fm hd inputs
  obtain ⟨c,d,hc'⟩ := align_family R Fm hm hp
  refine ⟨Fm,H,C,C',c,hc,hk,hH,ch,tu,dg,pair,cr,fix,hm,hp,?_⟩
  intro y
  obtain ⟨Y,hY,hw⟩ := hc.1 (max (max y 4) (max (max a b) d))
  simp only [max_le_iff] at hY
  refine ⟨Y,hY.1.1,hY.1.2,double_interval hY.1.2,?_⟩
  intro x hx hx'
  have win := hw x hx hx'
  refine ⟨win,Fm.Ix_win x win,fun i => ?_⟩
  obtain ⟨h₃,h₄,hl,_,hframe,hfixed⟩ := ha x (hY.2.1.1.trans hx) i
  obtain ⟨hv,ht⟩ := hb x (hY.2.1.2.trans hx) i
  exact ⟨⟨h₃,h₄,hl,hv,ht,hframe,hfixed⟩,hc' x (hY.2.2.trans hx) i⟩

#print axioms reserve28
#print axioms cell_of_input
#print axioms full_price_of_input
#print axioms prices_from_inputs
#print axioms maps_prices
#print axioms windows_with_base
end Cyrilumi.Cotes.Representations
end

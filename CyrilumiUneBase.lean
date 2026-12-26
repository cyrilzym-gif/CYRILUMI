import CyrilumiReserveBase

/-!
CYRILUMI · Choisir la base qui porte les deux estimations
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Sélection sous les deux hypothèses de degré de la première voie.
Les données de masse, de division et de transfert restent à réaliser.
Les types arithmétiques sont ceux de la formalisation Alpöge et Claude, ab0b7522.
-/
noncomputable section
namespace Cyrilumi.Cotes.Representations
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk UpperTheory.Top
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits
open Cyrilumi.Portee Cyrilumi.Cadre Cyrilumi.CreditFinal Cyrilumi.Selection

variable {eps : ℝ}

def PiecesOn (Fm : FamP eps) (e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, Cyrilumi.Cotes.SixPieces (Fm.L x i) C e

def OneBaseOn (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∃ S : SourceAt (Fm.D x i),
    S.df.WF ∧ ClassMaps (Fm.D x i) S.p (3 * (Fm.L x i).sc.b ^ 8) (lam0 (Fm.D x i)) ∧
    BaseInput (Fm.L x i) S (baseCut Fm x i A) C e

theorem one_suffices (Fm : FamP eps) {A e : ℝ}
    (six : PiecesOn Fm e) (one : OneBaseOn Fm A e) :
    ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, Aligned (Fm.L x i) (baseCut Fm x i A) C e := by
  obtain ⟨C₃,a,ha⟩ := six
  obtain ⟨C₉,b,hb⟩ := one
  refine ⟨max C₃ C₉,max (Fm.x1+1) (max a b),?_⟩
  intro x hx i
  simp only [max_le_iff] at hx
  have hx1 : Fm.x1 < x := by linarith only [hx.1]
  obtain ⟨S,wf,maps,h⟩ := hb x hx.2.2 i
  exact aligned_from_cell (Fm.sizes x hx1 i) (ha x hx.2.1 i) S wf maps (cell_of_input h)

theorem select_one_base
    (hEx : ReciprocityTheory.ChartRestriction.DS.G2.LargeGapExistence)
    (hHC : PI.UnitaryGroupMassFormula.HCFdegRGap.HCFdegRGap)
    (𝒟 : FamClass) (ψ : PChar) (e : ℝ) (A : ℝ → List ℝ → ℝ)
    (build : DesignExists 𝒟 3)
    (char : ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → CharacterClass ψ Fm)
    (mass : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => Cyrilumi.Cadre.MassInputs Fm)
    (six : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => PiecesOn Fm e)
    (base : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun {eps} Fm _ =>
      Cyrilumi.Cadre.MassInputs Fm → PiecesOn Fm e → OneBaseOn Fm (A eps Fm.cOut) e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps < δ → ∀ K : TransportedAlt,
      ∃ (Fm : FamP eps) (H C : ℝ), 𝒟 Fm ∧ Fm.Large K H ∧ 0 < H ∧
        ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧ CharacterClass ψ Fm ∧
        max (A eps Fm.cOut) (scalePower Fm.Ct) + 1 ≤ H ∧
        LevelPairFCyrilumi Fm ∧ FixedDivision Fm e H ∧
        ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ 4 ≤ Y ∧ 2 * Y ≤ Y ^ (3/2 : ℝ) ∧
          ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3/2 : ℝ) → x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) ∧
            ∀ i : Fm.Ix x, volY0 (Fm.D x i) = referenceMass (Fm.D x i) ∧
              Aggregate (Fm.D x i) (Fm.L x i).sc 0 ∧
              Aligned (Fm.L x i) (baseCut Fm x i (A eps Fm.cOut)) C e := by
  obtain ⟨a,ha,rows⟩ := (margin (Cyrilumi.CreditFinal.Ready 𝒟 3) A).and (mass.and (six.and base))
  obtain ⟨b,hb,build⟩ := build
  refine ⟨min (min a b) (1/52),lt_min (lt_min ha hb) (by norm_num),?_⟩
  intro eps he hs K
  have small := hs.trans_le (min_le_left _ _)
  obtain ⟨T,hT⟩ := rows eps he (small.le.trans (min_le_left _ _))
  obtain ⟨Fm,H,hD,_,hKT,hch,htu,hdg⟩ := build eps he
    (small.le.trans (min_le_right _ _)) (K.sup T)
  obtain ⟨hk,ht⟩ := (Fm.large_sup K T H).mp hKT
  obtain ⟨hm,hv,h6,hb⟩ := hT Fm H ⟨hD,⟨H,hch⟩,htu,hdg⟩ ht
  obtain ⟨p,hp⟩ := exact_on Fm hv
  obtain ⟨C,q,hq⟩ := one_suffices Fm h6 (hb hv h6)
  obtain ⟨⟨r,hr⟩,pair,fix⟩ := simultaneous hEx hHC Fm he (hs.trans_le (min_le_right _ _))
    htu hm (fun x hx i => (hp x hx i).2) hq
  have hpos : 0 < H := by
    have hu := le_max_right (A eps Fm.cOut) (power Fm.Ct)
    unfold power at hu hm
    linarith only [hu,hm,le_max_right Fm.Ct (5 : ℝ)]
  have hc := char Fm hD
  refine ⟨Fm,H,C,hD,hk,hpos,hch,htu,hdg,hc,hm,pair,fix,?_⟩
  intro y
  obtain ⟨Y,hY,hw⟩ := hc.1 (max (max y 4) (max p r))
  simp only [max_le_iff] at hY
  refine ⟨Y,hY.1.1,hY.1.2,double_interval hY.1.2,?_⟩
  intro x hx hx'
  have win := hw x hx hx'
  exact ⟨win,Fm.Ix_win x win,fun i =>
    ⟨(hp x (hY.2.1.trans hx) i).1,hr x (hY.2.2.trans hx) i⟩⟩

#print axioms one_suffices
#print axioms select_one_base
end Cyrilumi.Cotes.Representations
end

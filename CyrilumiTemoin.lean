import CyrilumiSimultane

/-!
CYRILUMI · Trois contrôles séparés, un témoin commun
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On reprend les structures de la formalisation Alpöge et Claude, ab0b7522.
La relation R délimite les réseaux admis à un point. Leur réalisation
et l'estimation de leur coût restent à démontrer arithmétiquement.
-/
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers

noncomputable section
namespace Cyrilumi.Cotes.Representations
variable {eps : ℝ} {D : D7} {L : SizeData₂ D}

/-- Les deux constantes peuvent être obtenues indépendamment. -/
theorem merge_constants (hs : SizesAt L) (C₃ C₉ e : ℝ) :
    (SixPieces L C₃ e → SixPieces L (max C₃ C₉) e) ∧
    ∀ j, limitAt L C₉ e j ≤ limitAt L (max C₃ C₉) e j := by
  have hb : 0 ≤ L.sc.b := (Real.exp_pos _).le
  have hl := sc_L_pos L
  have hx := sc_x_pos L
  have hB : 0 ≤ L.B0 := by
    change 0 ≤ (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L
    positivity
  have hN : 0 ≤ L.Nc := by
    change 0 ≤ (D.host.T2.card : ℝ) * D.R.k * L.sc.b * L.sc.L /
        ((D.R.n : ℝ) * rankBudget D.R L.sc.x L.sc.eps)
    unfold rankBudget
    positivity
  have ha := a_nonneg L
  have hla := (La_bounds hs.1 hs.2.2.1 hs.2.2.2.2.2.2.1).1
  constructor
  · rintro ⟨o,z,b,r,u,v⟩
    exact ⟨o,z,b,r,u,fun i j hj =>
      (v i j hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)⟩
  · intro j
    have hc : C₉ ≤ max C₃ C₉ := le_max_right _ _
    unfold limitAt
    gcongr

structure SourceAt (D : D7) where
  bs : DefBase D.what₂.LL
  df : DefSide bs
  n : IndefNum bs
  p : IndefSide df n

abbrev Rule := ∀ {D : D7}, SizeData₂ D → SourceAt D → Prop

def Admitted (R : Rule) (L : SizeData₂ D) (S : SourceAt D) : Prop :=
  R L S ∧ S.df.WF ∧ ClassMaps D S.p (3 * L.sc.b ^ 8) (lam0 D)

def WithMaps (R : Rule) (L : SizeData₂ D) (C e : ℝ) : Prop :=
  SixPieces L C e ∧ ∃ S, Admitted R L S

/-- Il suffit d'un maximiseur, même en cas d'ex æquo. -/
def PriceTest (R : Rule) (L : SizeData₂ D) (t C e : ℝ) : Prop :=
  ∀ S, Admitted R L S → ∃ j, (∀ k, wordScore L k ≤ wordScore L j) ∧
    ∃ s ≤ t, jointCost S.p s + 1 + lam0 D ≤ limitAt L C e j

theorem aligned_of_test (R : Rule) (hs : SizesAt L) {C₃ C₉ e t : ℝ}
    (hm : WithMaps R L C₃ e) (hp : PriceTest R L t C₉ e) :
    Aligned L t (max C₃ C₉) e := by
  obtain ⟨six,S,hS⟩ := hm
  obtain ⟨j,hj,s,hst,hsj⟩ := hp S hS
  obtain ⟨h6,hw⟩ := merge_constants hs C₃ C₉ e
  refine ⟨h6 six,S.bs,S.df,S.n,S.p,hS.2.1,hS.2.2,fun k => ?_⟩
  have hmono := joint_antitone (P := S.p) hS.2.1 hst
  have hmin : limitAt L C₉ e j ≤ limitAt L C₉ e k := by
    linarith only [score_identity L C₉ e j k,hj k]
  exact (add_le_add (add_le_add hmono le_rfl) le_rfl).trans
    (hsj.trans (hmin.trans (hw k)))

def MapsOn (R : Rule) (Fm : FamP eps) (e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, WithMaps R (Fm.L x i) C e

def PricesOn (R : Rule) (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x,
    PriceTest R (Fm.L x i) (baseCut Fm x i A) C e

theorem align_family (R : Rule) (Fm : FamP eps) {A e : ℝ}
    (hm : MapsOn R Fm e) (hp : PricesOn R Fm A e) :
    ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, Aligned (Fm.L x i) (baseCut Fm x i A) C e := by
  obtain ⟨C₃,a,ha⟩ := hm
  obtain ⟨C₉,b,hb⟩ := hp
  refine ⟨max C₃ C₉,max (Fm.x1 + 1) (max a b),?_⟩
  intro x hx i
  simp only [max_le_iff] at hx
  have hx1 : Fm.x1 < x := by linarith only [hx.1]
  exact aligned_of_test R (Fm.sizes x hx1 i) (ha x hx.2.1 i) (hb x hx.2.2 i)

#print axioms merge_constants
#print axioms aligned_of_test
#print axioms align_family
end Cyrilumi.Cotes.Representations
end

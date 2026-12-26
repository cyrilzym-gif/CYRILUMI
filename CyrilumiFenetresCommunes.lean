import CyrilumiVolumeExact

/-!
CYRILUMI · Des intervalles entiers avec des points effectifs
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
On déplie FReq.cls et GChi, CharacterBoxes/Supply (18, 22–23, 42–43),
dans les types de la formalisation Alpöge et Claude, ab0b7522.
La prémisse Selected est l'énoncé à relier au développement intégral.
-/
noncomputable section
namespace Cyrilumi.Cadre
open Formalism Formalism.HC Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.Lnk Formalism.MainNotions.StandardLattice
open Cyrilumi.Cotes Cyrilumi.Selection Cyrilumi.Portee Cyrilumi.PhaseV
open UpperTheory.Top

def CharacterClass (ψ : PChar) : FamClass := fun Fm =>
  Fm.toFamCore.Windows (3/2) ∧ ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x,
    EAtH (Level.cyc ψ) (Fm.D x i).host.toHostRaw (Fm.D x i).host.TT
      (Fm.L x i).sc.x (Fm.L x i).sc.eps 4 ∧
    VVle (Fm.D x i).host.E (Fm.D x i).R.t (Real.sqrt (Fm.L x i).sc.b)

def AtPoint {eps : ℝ} (Fm : FamP eps) (H C₃ C₄ x : ℝ) (i : Fm.Ix x) : Prop :=
  LinkDIV_at (Fm.L x i) C₃ 2 H ∧ Count_at (Fm.L x i) C₄ ∧ Lat_at (Fm.D x i) ∧
  volY0 (Fm.D x i) = referenceMass (Fm.D x i) ∧ VolumeAtTop (Fm.D x i) ∧
  Cyrilumi.QuotientHN.quotientCost (Fm.D x i)
    (frameMean (Fm.D x i) - x ^ H * (Fm.L x i).sc.b) 0 = 0 ∧
  Cyrilumi.QuotientHN.quotientCost (Fm.D x i) (cutoff Fm x i H) 0 = 0

def WindowsJoint (ψ : PChar) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps ≤ δ → ∀ K : TransportedAlt,
    ∃ (Fm : FamP eps) (H C₃ C₄ : ℝ), CharacterClass ψ Fm ∧ Fm.Large K H ∧
      0 < H ∧ ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧
      LevelPairFCyrilumi Fm ∧ DivisionCredit Fm 2 H ∧ FixedDivision Fm 2 H ∧
      ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ 4 ≤ Y ∧ 2 * Y ≤ Y ^ (3/2 : ℝ) ∧
        ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3/2 : ℝ) → x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) ∧
          ∀ i : Fm.Ix x, AtPoint Fm H C₃ C₄ x i

theorem double_interval {Y : ℝ} (h : 4 ≤ Y) : 2 * Y ≤ Y ^ (3/2 : ℝ) := by
  have hp : 0 < Y := by linarith
  have hs : 2 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by linarith)
  rw [show (3/2 : ℝ) = 1/2+1 by norm_num,Real.rpow_add hp,Real.rpow_one,← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right hs hp.le

theorem windows (ψ : PChar)
    (sel : Selected (fun Fm => CharacterClass ψ Fm ∧ MassInputs Fm)) :
    WindowsJoint ψ := by
  obtain ⟨_,δ,hδ,chooseF⟩ := retain_volume (CharacterClass ψ) sel
  refine ⟨δ,hδ,?_⟩
  intro eps he hs K
  obtain ⟨Fm,H,_,⟨hc,⟨b,hb⟩,_⟩,hk,hH,ch,tu,dg,_,_,_,pair,creditF,fixedF,C,C',a,_,ha⟩ :=
    chooseF eps he hs K
  refine ⟨Fm,H,C,C',hc,hk,hH,ch,tu,dg,pair,creditF,fixedF,?_⟩
  intro y
  obtain ⟨Y,hY,hw⟩ := hc.1 (max (max y 4) (max a b))
  simp only [max_le_iff] at hY
  refine ⟨Y,hY.1.1,hY.1.2,double_interval hY.1.2,?_⟩
  intro x hx hx'
  have hwin := hw x hx hx'
  refine ⟨hwin,Fm.Ix_win x hwin,fun i => ?_⟩
  obtain ⟨hd,hcount,hl,_,hframe,hfixed⟩ := ha x (hY.2.1.trans hx) i
  obtain ⟨hv,ht⟩ := hb x (hY.2.2.trans hx) i
  exact ⟨hd,hcount,hl,hv,ht,hframe,hfixed⟩

theorem one_windows (sel : Selected (fun Fm => CharacterClass PChar.one Fm ∧ MassInputs Fm)) :
    WindowsJoint PChar.one := windows PChar.one sel

#print axioms double_interval
#print axioms windows
#print axioms one_windows
end Cyrilumi.Cadre
end

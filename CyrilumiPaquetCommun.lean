import CyrilumiMemeSource

/-!
CYRILUMI · Des données locales à la sélection d'une famille
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Sélection conditionnelle. Les données de comptage, de masse, de division,
de représentation et les bornes locales restent des entrées explicites.
Types de référence d'Alpöge et Claude, ab0b7522.
-/
noncomputable section
namespace Cyrilumi.Transfert
open Formalism Formalism.HC Formalism.MainNotions Formalism.BasicNotions
open Formalism.MainNotions.Lnk UpperTheory.Top
open Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Cyrilumi.BudgetFinal Cyrilumi.PhaseV Formalism.FrobeniusOrbits
open Cyrilumi.Portee Cyrilumi.Cadre Cyrilumi.CreditFinal Cyrilumi.Selection
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations
open Cyrilumi.Blocs Cyrilumi.QuotientHN Cyrilumi.Paliers
open Formalism.MainNotions.PrimeDegreeVariant (frg)

variable {eps : ℝ} {D : D7}

def ConstructedOn (Fm : FamP eps) (A e : ℝ) : Prop :=
  ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, ∃ S : SourceAt (Fm.D x i),
    Nonempty (Packet (Fm.L x i) S C e) ∧ Presentation S ∧
    atBase S = baseCut Fm x i A ∧ S.n.de = 8 * frg (Fm.D x i)

def Together (L : SizeData₂ D) (t C e : ℝ) : Prop :=
  Cyrilumi.Cotes.SixPieces L C e ∧
  ∃ (S : SourceAt D) (Q : ℝ), S.df.WF ∧ atBase S = t ∧ 1 ≤ Q ∧
    ClassMaps D S.p Q (lam0 D) ∧ ClassMaps D S.p (3 * L.sc.b ^ 8) (lam0 D) ∧
    jointCost S.p t = S.p.muCC ∧ t + jointCost S.p t + 28 * lam0 D ≤ Q ∧
    (∀ u, jointCost S.p t + 1 + 28 * lam0 D ≤ Cyrilumi.Cotes.limitAt L C e u) ∧
    PassageAt D t (lam0 D) (S.p.muCC + 1 + lam0 D) ∧
    ∀ u, S.p.muCC + 1 + lam0 D ≤ Cyrilumi.Cotes.limitAt L C e u

theorem to_one_base (Fm : FamP eps) {A e : ℝ} (h : ConstructedOn Fm A e) :
    OneBaseOn Fm A e := by
  obtain ⟨C,x₀,hc⟩ := h
  refine ⟨C,max (Fm.x1+1) x₀,fun x hx i => ?_⟩
  simp only [max_le_iff] at hx
  have hx1 : Fm.x1 < x := by linarith only [hx.1]
  obtain ⟨S,⟨p⟩,geom,eq,hd⟩ := hc x hx.2 i
  rw [← eq]
  exact ⟨S,standard_capacity p geom (sizeG_of_family Fm hx1 i) hd⟩

theorem together_on (Fm : FamP eps) {A e : ℝ} (six : PiecesOn Fm e)
    (h : ConstructedOn Fm A e) :
    ∃ C x₀ : ℝ, ∀ x ≥ x₀, ∀ i : Fm.Ix x, Together (Fm.L x i) (baseCut Fm x i A) C e := by
  obtain ⟨C₃,a,ha⟩ := six
  obtain ⟨C,b,hc⟩ := h
  refine ⟨max C₃ C,max (Fm.x1+1) (max a b),fun x hx i => ?_⟩
  simp only [max_le_iff] at hx
  have hx1 : Fm.x1 < x := by linarith only [hx.1]
  have h6 := ha x hx.2.1 i
  obtain ⟨inc,hm⟩ := merge_constants (Fm.sizes x hx1 i) C₃ C e
  obtain ⟨S,⟨p⟩,geom,eq,hd⟩ := hc x hx.2.2 i
  obtain ⟨wf,maps,_⟩ := standard_capacity p geom (sizeG_of_family Fm hx1 i) hd
  obtain ⟨mq,hj,room,price,pass,hlim⟩ := same_source p geom h6.2.2.2.1
  rw [← eq]
  exact ⟨inc h6,S,p.Q,wf,rfl,p.one,mq,maps,hj,room,fun u => (price u).trans (hm u),
    pass,fun u => (hlim u).trans (hm u)⟩

theorem Together.aligned {L : SizeData₂ D} {t C e : ℝ} (h : Together L t C e) :
    Aligned L t C e := by
  obtain ⟨six,S,_,wf,_,_,_,maps,eq,_,_,_,lim⟩ := h
  refine ⟨six,_,_,_,S.p,wf,maps,fun u => ?_⟩
  rw [eq]
  exact lim u

theorem select_packet
    (𝒟 : FamClass) (ψ : PChar) (e : ℝ) (A : ℝ → List ℝ → ℝ)
    (build : DesignExists 𝒟 3)
    (char : ∀ {eps : ℝ} (Fm : FamP eps), 𝒟 Fm → CharacterClass ψ Fm)
    (mass : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => Cyrilumi.Cadre.MassInputs Fm)
    (count : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => CountF Fm)
    (six : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun Fm _ => PiecesOn Fm e)
    (packets : Closed (Cyrilumi.CreditFinal.Ready 𝒟 3) fun {eps} Fm _ =>
      Cyrilumi.Cadre.MassInputs Fm → CountF Fm → PiecesOn Fm e → ConstructedOn Fm (A eps Fm.cOut) e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ eps : ℝ, 0 < eps → eps < δ → ∀ K : TransportedAlt,
      ∃ (Fm : FamP eps) (H C C₄ : ℝ), 𝒟 Fm ∧ Fm.Large K H ∧ 0 < H ∧ 0 ≤ C₄ ∧
        ChosenE Fm 3 H ∧ TuSize Fm ∧ DGamSize Fm ∧ CharacterClass ψ Fm ∧
        max (A eps Fm.cOut) (scalePower Fm.Ct) + 1 ≤ H ∧
        CountF Fm ∧ LevelPairFCyrilumi Fm ∧ BaseDivision Fm e H ∧ FixedDivision Fm e H ∧
        OneBaseOn Fm (A eps Fm.cOut) e ∧
        ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧ 4 ≤ Y ∧ 2 * Y ≤ Y ^ (3/2 : ℝ) ∧
          ∀ x : ℝ, Y ≤ x → x ≤ Y ^ (3/2 : ℝ) → x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) ∧
            ∀ i : Fm.Ix x, volY0 (Fm.D x i) = referenceMass (Fm.D x i) ∧
              Count_at (Fm.L x i) C₄ ∧
              Together (Fm.L x i) (baseCut Fm x i (A eps Fm.cOut)) C e := by
  obtain ⟨a,ha,rows⟩ := (margin (Cyrilumi.CreditFinal.Ready 𝒟 3) A).and
    (mass.and (count.and (six.and packets)))
  obtain ⟨b,hb,build⟩ := build
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro eps he hs K
  obtain ⟨T,hT⟩ := rows eps he (hs.le.trans (min_le_left _ _))
  obtain ⟨Fm,H,hD,_,hKT,hch,htu,hdg⟩ := build eps he
    (hs.le.trans (min_le_right _ _)) (K.sup T)
  obtain ⟨hk,ht⟩ := (Fm.large_sup K T H).mp hKT
  obtain ⟨hm,hv,h4,h6,bp⟩ := hT Fm H ⟨hD,⟨H,hch⟩,htu,hdg⟩ ht
  have made := bp hv h4 h6
  obtain ⟨p,hp⟩ := exact_on Fm hv
  obtain ⟨C,q,hq⟩ := together_on Fm h6 made
  have div : BaseDivision Fm e H := by
    refine ⟨A eps Fm.cOut,C,q,hm,fun x hx i => ?_⟩
    obtain ⟨s,S,_,_,_,_,_,_,_,_,_,hpass,lim⟩ := hq x hx i
    have hl : 0 ≤ lam0 (Fm.D x i) := Real.log_natCast_nonneg _
    exact ⟨s,_,_,hl,hpass,lim⟩
  have hpos : 0 < H := by
    have hu := le_max_right (A eps Fm.cOut) (power Fm.Ct)
    unfold power at hu hm
    linarith only [hu,hm,le_max_right Fm.Ct (5 : ℝ)]
  have hc := char Fm hD
  obtain ⟨C₄,d,hn,hd⟩ := id h4
  refine ⟨Fm,H,C,C₄,hD,hk,hpos,hn,hch,htu,hdg,hc,hm,h4,count_pair Fm h4,div,
    fixed_of_base Fm div,to_one_base Fm made,?_⟩
  intro y
  obtain ⟨Y,hY,hw⟩ := hc.1 (max (max y 4) (max p (max d q)))
  simp only [max_le_iff] at hY
  refine ⟨Y,hY.1.1,hY.1.2,double_interval hY.1.2,?_⟩
  intro x hx hx'
  have win := hw x hx hx'
  exact ⟨win,Fm.Ix_win x win,fun i =>
    ⟨(hp x (hY.2.1.trans hx) i).1,hd x (hY.2.2.1.trans hx) i,hq x (hY.2.2.2.trans hx) i⟩⟩

#print axioms to_one_base
#print axioms together_on
#print axioms Together.aligned
#print axioms select_packet
end Cyrilumi.Transfert
end

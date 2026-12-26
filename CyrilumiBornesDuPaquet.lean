import CyrilumiCibleEntiere

/-!
CYRILUMI · Des données aux places finies au prix commun et à la capacité
Cyril Szymanski avec ChatGPT et Codex, 26 décembre 2026.
Les champs sont inspirés de DivInputs0R et de RecNums.divIneq dans
la formalisation Alpöge et Claude, ab0b7522. Les données des places
peuvent dépendre du mot. Le réseau, la normalisation et l'échelle sont fixes.
-/
open Finset NumberField Module IsDedekindDomain Formalism.HN Formalism.BasicNotions
open Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.Cotes Cyrilumi.Cotes.Representations Cyrilumi.QuotientHN
open Cyrilumi.Paliers Cyrilumi.Portee Cyrilumi.Blocs Cyrilumi.AmontBase

noncomputable section
namespace Cyrilumi.Transfert
variable {D : D7} {S : SourceAt D} {L : SizeData₂ D} {C e : ℝ}

/-- Les coûts locaux majorés sont calculés sur la base de S. -/
structure Places (S : SourceAt D) where
  b : BasePlaces S.p
  LG : ℝ
  E3 : ℝ
  E2 : S.bs.J → ℝ
  gy : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ
  η : HeightOneSpectrum (𝓞 D.what₂.LL) → S.bs.J → ℝ
  gram : ∀ y ∈ b.Sy, (vw y (S.df.Gm b.eb (S.p.μ y) y) : ℝ) ≤ (S.p.D : ℝ) * gy y
  total : ∑ y ∈ b.Sy, lw y * gy y ≤ LG
  minor : ∀ y ∈ S.p.Tw, ∀ j, (jw (S.df.HT j (S.p.μ y)) y (S.df.Tl j (S.p.μ y)) : ℝ) ≤
    ((ramw y : ℝ) * S.n.J0 (S.p.μ y) y j) * (S.p.D : ℝ) + η y j
  minors : ∀ j, ∑ y ∈ S.p.Tw, lw y * η y j / (S.p.D : ℝ) ≤ E2 j
  twist : ∑ y ∈ b.Sy, lw y * (2 / ellw y ^ 2) ≤ E3

def phi (S : SourceAt D) : ℝ :=
  ∑ j, ∑ y ∈ S.p.Tw, lw y * ((ramw y : ℝ) * S.n.F0 y j)

def budget (r : Places S) : ℝ :=
  (∑ j, S.n.l3 j) + 2 * phi S + r.LG + (∑ j, (S.n.E1 j + r.E2 j)) + r.E3

def atBase (S : SourceAt D) := S.n.hh - meanLog S.p.κ

theorem dual_from_places (wf : S.df.WF) (r : Places S) :
    S.p.muCC - meanLog S.p.κ ≤ budget r := by
  letI : IsTotallyComplex D.what₂.LL := D.tcLL
  have hh : S.p.muCC ≤ meanLog S.p.κ + (∑ j, S.n.l3 j) + 2 * phi S +
      r.LG + (∑ j, (S.n.E1 j + r.E2 j)) + r.E3 :=
    S.p.boundsMu Formalism.DivisorInequality.slope_bounds spectral_determinant_formula
      gram_determinant_quotient_metric lattice_gluing ramified_basic_bound wf
      r.b.untwisted r.b.eb r.b.basis r.b.Sy r.b.cover r.b.outside
      r.LG r.E3 r.E2 r.gy r.η r.gram r.total r.minor r.minors r.twist
  unfold budget
  linarith only [hh]

/-- Les termes de récurrence sont ceux du mot u. -/
structure WordData (L : SizeData₂ D) (S : SourceAt D) (C e : ℝ) (u : D.what₂.Word)
    extends Places S where
  mainTerm : ℝ
  El3 : ℝ
  err : ℝ
  c : ℝ
  m : ℝ
  l : ℝ
  h : ℝ
  rhs : ℝ
  main : (∑ j, S.n.l3 j) ≤ mainTerm + El3
  error : El3 + LG + (∑ j, (S.n.E1 j + E2 j)) + E3 ≤ err
  div : DivisionRule mainTerm err (1 + c * (m * l)) h rhs
  const28 : 28 ≤ c
  m1 : 1 ≤ m
  group : S.n.la ≤ l
  tie : h - meanLog S.p.κ = D.div.h u
  bound : rhs ≤ L.MAIN u + C * (D.host.TT.card : ℝ) * L.sc.a * L.La +
    C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (e * L.sc.eps)

theorem word_from_places (wf : S.df.WF) (la : S.n.la = lam0 D) (fo : 2 * phi S = L.Fo)
    {u : D.what₂.Word} (r : WordData L S C e u) :
    S.p.muCC + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  have hb := dual_from_places wf r.toPlaces
  unfold budget at hb
  have hl : lam0 D ≤ r.l := la.ge.trans r.group
  have h0 : 0 ≤ lam0 D := Real.log_natCast_nonneg _
  have hm : lam0 D ≤ r.m * r.l := hl.trans (le_mul_of_one_le_left (h0.trans hl) r.m1)
  have hc : 28 * lam0 D ≤ r.c * (r.m * r.l) :=
    mul_le_mul r.const28 hm h0 (by linarith only [r.const28])
  have hd := (rule_iff _ _ _ _ _).mp r.div
  unfold limitAt
  linarith only [hb,r.main,r.error,hc,hd,r.tie,r.bound,fo]

structure Packet (L : SizeData₂ D) (S : SourceAt D) (C e : ℝ) where
  wf : S.df.WF
  la : S.n.la = lam0 D
  fo : 2 * phi S = L.Fo
  fun0 : S.p.toIndefData.FUN S.n
  rows : ∀ u, WordData L S C e u
  Q : ℝ
  one : 1 ≤ Q
  nonneg : 0 ≤ S.n.de
  small : 3 * S.n.de * Q ≤ 1
  room : budget (rows D.u₀).toPlaces + S.n.hh + 28 * S.n.la ≤ Q

theorem point_bounds (p : Packet L S C e) :
    jointCost S.p (atBase S) = S.p.muCC ∧
    atBase S + jointCost S.p (atBase S) + 28 * lam0 D ≤ p.Q ∧
    ∀ u, jointCost S.p (atBase S) + 1 + 28 * lam0 D ≤ limitAt L C e u := by
  have eq := (no_loss_iff S p.wf (atBase S)).mpr p.fun0
  rw [eq]
  refine ⟨rfl,?_,fun u => word_from_places p.wf p.la p.fo (p.rows u)⟩
  have room := p.room
  rw [p.la] at room
  unfold atBase
  linarith only [dual_from_places p.wf (p.rows D.u₀).toPlaces,room]

theorem point_passage (p : Packet L S C e) (hr : D.RRFull)
    (maps : ClassMaps D S.p p.Q (lam0 D)) :
    PassageAt D (atBase S) (lam0 D) (S.p.muCC + 1 + lam0 D) ∧
    ∀ u, S.p.muCC + 1 + lam0 D ≤ limitAt L C e u := by
  obtain ⟨hz,hq,hp⟩ := point_bounds p
  have h0 : 0 ≤ lam0 D := Real.log_natCast_nonneg _
  have room : atBase S + jointCost S.p (atBase S) ≤ p.Q := by linarith only [hq,h0]
  have h := (passage_joint_cost p.wf hr maps p.one room).2
  rw [hz] at h
  refine ⟨h,fun u => ?_⟩
  linarith only [hp u,hz,h0]

#print axioms dual_from_places
#print axioms word_from_places
#print axioms point_bounds
#print axioms point_passage
end Cyrilumi.Transfert
end

import CyrilumiTransfert
/-!
CYRILUMI · 25 décembre 2026 · Critère commun pour deux estimations
Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Le calcul est scalaire. Les deux inégalités de transport de degré sont
des hypothèses explicites, discutées dans la note mathématique.
-/
open Std Lean.Grind
namespace Cyrilumi.Transfert
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

theorem move_cut {B m Q : F} (xs : List (Part F)) (h : ∀ z ∈ xs, 0 ≤ z.r)
    (hq : 0 ≤ Q) (hcut : B-m ≤ Q) :
    excess base m xs ≤ excess base B xs + Q * mass base xs := by
  induction xs with
  | nil => simp only [excess, mass, total]; grind
  | cons x xs ih =>
    have hh := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hr := h x (List.mem_cons_self ..)
    have h₀ := OrderedRing.mul_le_mul_of_nonneg_right hq hr
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hcut hr
    have hx : pos (x.d - m*x.r) ≤ pos (x.d - B*x.r) + Q*x.r := by
      unfold pos
      split <;> split <;> grind
    simp only [excess, mass, total, base] at hh ⊢
    grind

omit [DecidableLE F] in
theorem multiplicity {r s p n δ : F} (hr : 0 < r) (hp : 0 < p) (hd3 : 3*δ ≤ 1)
    (hmin : (1-δ)*p*r ≤ s) (hmax : n ≤ (1+δ)*p) :
    n*r ≤ 2*s := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hd3 (show 0 ≤ p by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right
    (show n ≤ 2*((1-δ)*p) by grind) (show 0 ≤ r by grind)
  grind

omit [DecidableLE F] in
theorem target_budget {r s p n δ E D b : F} (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hd3 : 3*δ ≤ 1) (hmin : (1-δ)*p*r ≤ s) (hmax : n ≤ (1+δ)*p)
    (he : 0 ≤ E) (hb : E ≤ 3*b) (hgeom : D*s ≤ n*r*E) : D ≤ 6*b := by
  have h₀ := OrderedRing.mul_le_mul_of_nonneg_right (multiplicity hr hp hd3 hmin hmax) he
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hb (show 0 ≤ s by grind)
  apply Classical.byContradiction
  intro h
  have h₂ := OrderedRing.mul_lt_mul_of_pos_right (show 6*b < D by grind) hs
  grind

theorem common_budget {δ m n μ₀ μ₁ B L Λ Q E b D p N S : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hr : 0 < mass base xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : 2*n ≤ 2*μ₁ + 19*L)
    (hl : L ≤ Λ) (hQ : 0 ≤ Q) (hcut : B-μ₀+4*L ≤ Q) (hqδ : 3*δ*Q ≤ 1)
    (he : 0 ≤ E) (heδ : 6*δ*E ≤ 31*Λ) (hb : E ≤ 3*b)
    (hbase : excess base (B+L) xs ≤ E * mass base xs)
    (hS : 0 < S) (hp : 0 < p)
    (hmin : (1-δ)*p*mass base xs ≤ S) (hmax : N ≤ (1+δ)*p)
    (hgeom : D*S ≤ N*mass base xs*E) :
    -μ₁ ≤ -μ₀ + 1 + 28*Λ ∧ D ≤ 6*b := by
  have hx := move_cut (B := B+L) (m := m) xs (fun z hz => (ok z hz).1) hQ (by grind)
  have hv : excess base m xs ≤ (Q+E)*mass base xs := by grind
  have hm' := direct_H1 xs ok hd hd3 (show 0 ≤ Q+E by grind) hr hm hn hv h₀ h₁
  exact ⟨by grind, target_budget hr hS hp hd3 hmin hmax he hb hgeom⟩

/-- Comparaison renforcée obtenue lorsque les cartes retour sont disponibles. -/
theorem common_budget_sharp {δ m n μ₀ μ₁ B L Λ Q E b D p N S : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hr : 0 < mass base xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : n ≤ μ₁ + 3*L)
    (hl : L ≤ Λ) (hQ : 0 ≤ Q) (hcut : B-μ₀+4*L ≤ Q) (hqδ : 3*δ*Q ≤ 1)
    (he : 0 ≤ E) (heδ : 3*δ*E ≤ 22*Λ) (hb : E ≤ 3*b)
    (hbase : excess base (B+L) xs ≤ E * mass base xs)
    (hS : 0 < S) (hp : 0 < p)
    (hmin : (1-δ)*p*mass base xs ≤ S) (hmax : N ≤ (1+δ)*p)
    (hgeom : D*S ≤ N*mass base xs*E) :
    -μ₁ ≤ -μ₀ + 1 + 28*Λ ∧ D ≤ 6*b := by
  have hx := move_cut (B := B+L) (m := m) xs (fun z hz => (ok z hz).1) hQ (by grind)
  have hv : excess base m xs ≤ (Q+E)*mass base xs := by grind
  have hm' := (direct xs ok hd hd3 (show 0 ≤ Q+E by grind) hr hm hn hv).2
  exact ⟨by grind, target_budget hr hS hp hd3 hmin hmax he hb hgeom⟩

#print axioms common_budget_sharp
#print axioms move_cut
#print axioms multiplicity
#print axioms target_budget
#print axioms common_budget
end Cyrilumi.Transfert

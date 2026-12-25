import CyrilumiCompensation

/-!
CYRILUMI · Choisir le prix commun maximal dans la division
Cyril Szymanski avec ChatGPT et Codex. Le minimum des plafonds est
supposé atteint. Les comparaisons de rang restent des hypothèses.
-/
open Std Lean.Grind
namespace Cyrilumi.Paliers
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

theorem gain_anti (x : Profile F) (hw : ∀ z ∈ x, 0 ≤ z.2)
    {s t : F} (hle : s ≤ t) : gain x t ≤ gain x s := by
  induction x with
  | nil => simp [gain,total]
  | cons z zs ih =>
    have h := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have hz := hw z (List.mem_cons_self ..)
    have hh : (if t ≤ z.1 then z.1-t else 0) ≤ (if s ≤ z.1 then z.1-s else 0) := by
      split <;> split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hh hz
    simp only [gain,total] at h ⊢
    grind

def residual (y : Profile F) (B R p : F) :=
  avg y + defic y (B+p-R) - p

theorem residual_eq (y : Profile F) (my : mass y = 1) (B R p : F) :
    residual y B R p = B - R + gain y (B+p-R) := by
  have := unit_balance my (B+p-R)
  unfold residual
  grind

/-- Une majoration du prix donne une minoration du reste. -/
theorem residual_anti (y : Profile F) (my : mass y = 1) (wy : ∀ e ∈ y, 0 ≤ e.2)
    {B R p S : F} (hp : p ≤ S) : residual y B R S ≤ residual y B R p := by
  rw [residual_eq y my, residual_eq y my]
  have := gain_anti y wy (show B+p-R ≤ B+S-R by grind)
  grind

/-- S est le plus grand prix autorisé par toutes les divisions.
L'énoncé inclut le cas où S est inférieur à la moyenne du dual. -/
theorem best_price {ι : Type} (L : ι → F) {S B R : F}
    (least : ∀ i, S ≤ L i) (attained : ∃ i, L i = S)
    (y : Profile F) (my : mass y = 1) (wy : ∀ e ∈ y, 0 ≤ e.2) :
    (∃ p, avg y ≤ p ∧ (∀ i, p ≤ L i) ∧ defic y (B+p-R) ≤ p-avg y) ↔
      gain y (B+S-R) ≤ R-B := by
  have hh := residual_eq y my B R S
  constructor
  · rintro ⟨p,_,h,hp⟩
    obtain ⟨i,hi⟩ := attained
    have hs : p ≤ S := by rw [← hi]; exact h i
    have hr := residual_anti y my wy (B := B) (R := R) hs
    unfold residual at hh hr
    grind
  · intro hg
    have hd := defic_nonneg y (B+S-R) wy
    unfold residual at hh
    exact ⟨S,by grind,least,by grind⟩

def opposite (x : Profile F) : Profile F := x.map (fun v => (-v.1,v.2))

theorem opposite_defic (y : Profile F) (t : F) :
    defic (opposite y) (-t) = gain y t := by
  induction y with
  | nil => simp [opposite, gain, defic, total]
  | cons z zs ih =>
    simp only [opposite, List.map_cons, defic, gain, total] at ih ⊢
    rw [ih]
    split <;> split <;> grind

/-- Le seul test numérique sur le réseau de lignes à un seuil connu. -/
theorem primal_test (y : Profile F) (my : mass y = 1) (B R S : F) :
    defic y (B+S-R) ≤ S-avg y ↔ defic (opposite y) (R-B-S) ≤ R-B := by
  rw [show R-B-S = -(B+S-R) by grind, opposite_defic]
  have := unit_balance my (B+S-R)
  grind

theorem word_test (y : Profile F) (wy : ∀ e ∈ y, 0 ≤ e.2) (S R m : F) :
    (∃ d, m ≤ d+R ∧ avg y + defic y d ≤ S) ↔ avg y + defic y (m-R) ≤ S := by
  constructor
  · rintro ⟨d,h,h'⟩
    have := defic_mono y wy (show m-R ≤ d by grind)
    grind
  · intro h
    exact ⟨m-R,by grind,h⟩

theorem base_test (x y : Profile F) {B S R H β : F} (my : mass y = 1)
    (lo : ∀ t, below (opposite y) (t-H) ≤ (1+β)*below x t)
    (h : (1+β)*defic x (H+R-B-S) ≤ R-B) :
    defic y (B+S-R) ≤ S-avg y := by
  apply (primal_test y my B R S).mpr
  have hh := compare_defic (opposite y) x H 0 1 (1+β) (H+R-B-S)
    (fun t => by have := lo t; rw [show t-0 = t by grind]; grind)
  rw [show H+R-B-S-H = R-B-S by grind,show H+R-B-S-0 = H+R-B-S by grind] at hh
  grind

theorem close_at_price (x y : Profile F) {B S U R η : F}
    (mx : mass x = 1) (my : mass y = 1)
    (wx : ∀ e ∈ x, 0 ≤ e.2) (wy : ∀ e ∈ y, 0 ≤ e.2)
    (hu : 0 ≤ U) (hr : 0 < R)
    (mean : avg x = B+S) (top : ∀ e ∈ x, e.1 ≤ B+S+U)
    (rank : ∀ t, B+S-R < t → t ≤ B+S+U → below y t ≤ η+8*below x t)
    (test : defic (opposite y) (R-B-S) ≤ R-B) :
    (U+R)*(B-η*R) ≤ 8*R*U := by
  have ht := (primal_test y my B R S).mpr test
  have hd : B + avg y + (S-avg y) = B+S := by grind
  have h := compensate x y (q := B+avg y) (z := S-avg y) (U := U) (R := R) (η := η)
    mx my wx wy hu hr (by rw [hd]; exact mean) (by rw [hd]; exact top)
    (by rw [hd]; exact rank) (by rw [hd]; exact ht)
  rw [show B + avg y - avg y = B by grind] at h
  exact h

#print axioms gain_anti
#print axioms residual_eq
#print axioms residual_anti
#print axioms best_price
#print axioms opposite_defic
#print axioms primal_test
#print axioms word_test
#print axioms base_test
#print axioms close_at_price
end Cyrilumi.Paliers

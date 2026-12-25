import Init

/-!
CYRILUMI · 25 décembre 2026 · Seuils et pentes extrêmes.
Note de recherche conditionnelle. Projet de Cyril Szymanski. Code produit par ChatGPT et Codex.
Lean 4.33.1. Aucune dépendance externe à la distribution de Lean.

F est un corps totalement ordonné. Chaque ligne représente un intervalle
de largeur w et les parts A, Q de pentes sources et cibles sous son seuil.
On travaille sans division : V = U + R, W = U + βR, θ = W/V si V > 0.
-/
open Std Lean.Grind
namespace Cyrilumi
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

structure Band (F : Type) where
  width : F
  a : F
  q : F

def valid (β : F) (z : Band F) : Prop :=
  0 ≤ z.width ∧ 0 ≤ z.a ∧ 0 ≤ z.q ∧ z.q ≤ 1 ∧ z.q ≤ β + 8*z.a

def area (f : Band F → F) : List (Band F) → F
  | [] => 0
  | z :: zs => z.width * f z + area f zs

def low (x y : F) : F := if x ≤ y then x else y

-- L'interpolation combine la borne de rang et la borne triviale Q ≤ 1.
theorem one_band {U R β A Q : F} (hU : 0 ≤ U) (hR : 0 ≤ R) (hA : 0 ≤ A)
    (hQ : Q ≤ 1) (h : Q ≤ β + 8*A) :
    (U+R)*Q ≤ low ((U+R)*Q) (U+β*R) + 8*R*A := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hQ hU
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h hR
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hA hR
  unfold low
  split <;> grind

theorem profile {U R β : F} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (zs : List (Band F)) (hz : ∀ z ∈ zs, valid β z) :
    (U+R)*area Band.q zs ≤ area (fun z => low ((U+R)*z.q) (U+β*R)) zs +
      8*R*area Band.a zs := by
  induction zs with
  | nil => simp only [area]; grind
  | cons z zs ih =>
    have ht := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    obtain ⟨hw,ha,_,hq,h⟩ := hz z (List.mem_cons_self ..)
    have hstep := OrderedRing.mul_le_mul_of_nonneg_left (one_band hU hR ha hq h) hw
    simp only [area]
    grind

-- L est la perte signée q−μ(C). Le budget sur la queue porte sur les
-- déficits POSITIFS. La version signée est discutée dans la note.
theorem bound {U R β L : F} (hU : 0 ≤ U) (hR : 0 ≤ R)
    (zs : List (Band F)) (hz : ∀ z ∈ zs, valid β z)
    (hsrc : area Band.a zs ≤ U) (htgt : L+U ≤ area Band.q zs)
    (htail : area (fun z => low ((U+R)*z.q) (U+β*R)) zs ≤ (U+β*R)*(U+R)) :
    (U+R)*L ≤ (U+R)*(β*R) + 8*R*U := by
  have h := profile hU hR zs hz
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hsrc hR
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left htgt (show 0 ≤ U+R by grind)
  grind

#print axioms one_band
#print axioms profile
#print axioms bound

-- Raccord avec la perte de rang d Q ≤ g + 4 A et le budget de phase V.
omit [DecidableLE F] in
theorem from_rank {d Q A g β : F} (hQ : 0 ≤ Q) (hd : 1 ≤ 2*d)
    (hg : 2*g ≤ β) (h : d*Q ≤ g + 4*A) : Q ≤ β + 8*A := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_right hd hQ
  grind

-- Une version sans division valable pour un seuil arbitraire.
-- v ≥ 0 est le poids du plafond 1, r ≥ 0 celui de la comparaison des rangs.
-- Le choix v = 0, r = 1 correspond à la fraction β.
theorem flexible {v r U β L : F} (hv : 0 ≤ v) (hr : 0 ≤ r)
    (zs : List (Band F)) (hz : ∀ z ∈ zs, valid β z)
    (hsrc : area Band.a zs ≤ U) (htgt : L+U ≤ area Band.q zs) :
    (v+r)*(L+U) ≤ area (fun z => low ((v+r)*z.q) (v+β*r)) zs + 8*r*U := by
  have h := profile hv hr zs hz
  have hs := OrderedRing.mul_le_mul_of_nonneg_left hsrc hr
  have ht := OrderedRing.mul_le_mul_of_nonneg_left htgt (show 0 ≤ v+r by grind)
  grind

-- Avec la fraction β, la perte devient (7+β)U+βR.
theorem ceiling {U R β L : F} (zs : List (Band F)) (hz : ∀ z ∈ zs, valid β z)
    (hsrc : area Band.a zs ≤ U) (htgt : L+U ≤ area Band.q zs)
    (htail : area (fun z => low z.q β) zs ≤ β*(U+R)) :
    L ≤ (7+β)*U + β*R := by
  have h := flexible (v := 0) (r := 1) (by grind) (by grind) zs hz hsrc htgt
  simp only [AddCommMonoid.zero_add, Semiring.one_mul, Semiring.mul_one] at h
  grind

-- Même conclusion pour un ensemble de translatés, avec un budget global.
-- Les largeurs sont pondérées par la masse du translaté. Le lemme suivant
-- certifie que juxtaposer les lignes additionne les contributions.
omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [DecidableLE F] in
theorem append_area (f : Band F → F) (x y : List (Band F)) :
    area f (x ++ y) = area f x + area f y := by
  induction x with
  | nil => simp only [List.nil_append, area]; grind
  | cons z zs ih =>
    simp only [List.cons_append, area, ih]
    grind

-- Gain exact multiplié par U+R par rapport à la borne rationnelle.
omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [DecidableLE F] in
theorem gain_identity (U R β : F) :
    (U+R)*(β*R) + 8*R*U - (U+R)*((7+β)*U + β*R) =
    U*((1-β)*(U+R)-8*U) := by grind

-- Un auxiliaire de raccord numérique pour l'étape M7.
omit [DecidableLE F] in
theorem m7 {q μ P G M K Lp MLo B : F}
    (hq : q = G + μ - M - K - MLo) (hp : P - G ≤ Lp) (hb : q - μ ≤ B) :
    P - M ≤ K + Lp + MLo + B := by grind

-- Famille témoin. Les équations expriment une égalité de moyennes.
-- λ porte sur les pires valeurs Y, de hauteurs D et a.
-- La marge est positive pour λ > θ et a < U+R.
omit [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F] [DecidableLE F] in
theorem sharp_identity {U R β a D p : F}
    (ha : (1-β)*a = 8*U) (hD : β*(D-a) = p*(U+R-a)) :
    (U+R)*(β*D + (1-β)*a - U) - ((U+R)*(β*R) + 8*R*U) =
    (p*(U+R)-(U+β*R))*(U+R-a) := by
  have e₁ := congrArg (fun y => R*y) ha
  have e₂ := congrArg (fun y => (U+R)*y) hD
  change R*((1-β)*a) = R*(8*U) at e₁
  change (U+R)*(β*(D-a)) = (U+R)*(p*(U+R-a)) at e₂
  grind

#print axioms from_rank
#print axioms flexible
#print axioms ceiling
#print axioms append_area
#print axioms gain_identity
#print axioms m7
#print axioms sharp_identity


-- Réduction du contrôle cible à un coût moyen au seuil κ−W.
-- Les bandes de gauche couvrent [0,U+R/2], celles de droite la suite.
-- La grandeur L est la perte signée, βR=12b. Aucune division dans la preuve.

theorem low_both (x y : F) : low x y ≤ x ∧ low x y ≤ y := by
  unfold low
  split <;> grind

theorem cut_left {V W β : F} (xs : List (Band F)) (hz : ∀ z ∈ xs, valid β z) :
    area (fun z => low (V*z.q) W) xs ≤ W * area (fun _ => 1) xs := by
  induction xs with
  | nil => simp only [area]; grind
  | cons z zs ih =>
    have ht := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    have hw := (hz z (List.mem_cons_self ..)).1
    have hl := OrderedRing.mul_le_mul_of_nonneg_left (low_both (V*z.q) W).2 hw
    simp only [area]
    grind

theorem cut_right {V W β : F} (xs : List (Band F)) (hz : ∀ z ∈ xs, valid β z) :
    area (fun z => low (V*z.q) W) xs ≤ V * area Band.q xs := by
  induction xs with
  | nil => simp only [area]; grind
  | cons z zs ih =>
    have ht := ih (fun y hy => hz y (List.mem_cons_of_mem _ hy))
    have hw := (hz z (List.mem_cons_self ..)).1
    have hl := OrderedRing.mul_le_mul_of_nonneg_left (low_both (V*z.q) W).1 hw
    simp only [area]
    grind

omit [DecidableLE F] in
theorem four_costs {q κ W m a g e h : F}
    (hq : q ≤ m - h) (hm : m ≤ a + g + e)
    (h1 : a ≤ W) (h2 : g ≤ W) (h3 : e ≤ W) (h4 : -h-κ ≤ W) :
    q ≤ κ + 4*W := by grind

omit [DecidableLE F] in
theorem shift {q κ W U R z₀ : F} (hq : q ≤ κ+4*W) (hs : 10*W ≤ R) :
    2*(q+U-z₀) - (2*U+R) ≤ 2*(κ-W-z₀) := by grind

omit [DecidableLE F] in
theorem half_numeric {U R β b L0 L1 : F}
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hβ : β ≤ 1) (hb : β*R = 12*b)
    (hL : 2*L0 = 2*U + R) (hQ : L1 ≤ 6*b) :
    (U+β*R)*L0 + (U+R)*L1 ≤ (U+β*R)*(U+R) := by
  have hm := OrderedRing.mul_le_mul_of_nonneg_left hβ hu
  have hm' := OrderedRing.mul_le_mul_of_nonneg_right hm hr
  have hw := OrderedRing.mul_le_mul_of_nonneg_left hQ (show 0 ≤ U+R by grind)
  have he := congrArg (fun x => (U+β*R)*x) hL
  have hb' := congrArg (fun x => (U+R)*x) hb
  change (U+β*R)*(2*L0) = (U+β*R)*(2*U+R) at he
  change (U+R)*(β*R) = (U+R)*(12*b) at hb'
  grind

theorem half_budget {U R β b L : F}
    (hu : 0 ≤ U) (hr : 0 ≤ R) (hβ : β ≤ 1) (hb : β*R = 12*b)
    (xs ys : List (Band F)) (hx : ∀ z ∈ xs, valid β z) (hy : ∀ z ∈ ys, valid β z)
    (hsrc : area Band.a (xs++ys) ≤ U) (htgt : L+U ≤ area Band.q (xs++ys))
    (hwidth : 2 * area (fun _ => 1) xs = 2*U+R)
    (hcost : area Band.q ys ≤ 6*b) :
    (U+R)*L ≤ (U+R)*(β*R) + 8*R*U := by
  have hz : ∀ z ∈ xs++ys, valid β z := by
    intro z h
    exact (List.mem_append.mp h).elim (hx z) (hy z)
  refine bound hu hr (xs++ys) hz hsrc htgt ?_
  rw [append_area]
  have hl := cut_left (V:=U+R) (W:=U+β*R) xs hx
  have ht := cut_right (V:=U+R) (W:=U+β*R) ys hy
  have hn := half_numeric hu hr hβ hb hwidth hcost
  grind

#print axioms four_costs
#print axioms shift
#print axioms half_numeric
#print axioms half_budget

end Cyrilumi

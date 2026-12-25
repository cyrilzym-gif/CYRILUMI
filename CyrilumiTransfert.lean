import Init

/-!
CYRILUMI · Cyril Szymanski · 25 décembre 2026
Transfert des moyennes entre deux niveaux. Travail réalisé avec assistance IA.
Lean 4.33.1. Ce module autonome établit uniquement des implications scalaires.
Les hypothèses arithmétiques sur les degrés des composantes restent à vérifier.
-/
open Std Lean.Grind
namespace Cyrilumi.Transfert

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

structure Part (F : Type) where
  r : F
  d : F
  w : F

def total (f : Part F → F) : List (Part F) → F
  | [] => 0
  | z :: zs => f z + total f zs

def pos (a : F) : F := if 0 ≤ a then a else 0
def mass (f : Part F → F) (xs : List (Part F)) := total (fun z => f z * z.r) xs
def degree (f : Part F → F) (xs : List (Part F)) := total (fun z => f z * z.d) xs
def excess (f : Part F → F) (m : F) (xs : List (Part F)) :=
  total (fun z => f z * pos (z.d - m*z.r)) xs

def admissible (δ : F) (z : Part F) : Prop :=
  0 ≤ z.r ∧ 1-δ ≤ z.w ∧ z.w ≤ 1+δ

def window (δ a : F) (f g : Part F → F) (z : Part F) : Prop :=
  0 ≤ z.r ∧ 0 ≤ f z ∧ (1-δ)*f z ≤ a*g z ∧ a*g z ≤ (1+δ)*f z

-- Deux systèmes de pondération f et g, à une constante de normalisation a près.
theorem one {δ p h x : F} (lo : (1-δ)*p ≤ h) (hi : h ≤ (1+δ)*p) :
    (1+δ)*p*x - 2*δ*p*pos x ≤ h*x ∧ h*x ≤ (1-δ)*p*x + 2*δ*p*pos x := by
  unfold pos
  split
  · next hx =>
      have a := OrderedRing.mul_le_mul_of_nonneg_right lo hx
      have b := OrderedRing.mul_le_mul_of_nonneg_right hi hx
      grind
  · next hx =>
      have a := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0 ≤ -x by grind)
      have b := OrderedRing.mul_le_mul_of_nonneg_right lo (show 0 ≤ -x by grind)
      grind

theorem aggregate {δ a : F} (f g : Part F → F) (m : F) (xs : List (Part F))
    (ok : ∀ z ∈ xs, window δ a f g z) :
    (1-δ)*mass f xs ≤ a*mass g xs ∧
    (1+δ)*(degree f xs - m*mass f xs) - 2*δ*excess f m xs ≤
      a*(degree g xs - m*mass g xs) ∧
    a*(degree g xs - m*mass g xs) ≤
      (1-δ)*(degree f xs - m*mass f xs) + 2*δ*excess f m xs := by
  induction xs with
  | nil => simp only [mass, degree, excess, total]; grind
  | cons z zs ih =>
    obtain ⟨rm, de⟩ := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    obtain ⟨hr, _, lo, hi⟩ := ok z (List.mem_cons_self ..)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right lo hr
    have h₂ := one (x := z.d - m*z.r) lo hi
    simp only [mass, degree, excess, total] at rm de ⊢
    grind

omit [DecidableLE F] in
theorem loss_bound {δ V R S m n : F}
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < R)
    (hs : (1-δ)*R ≤ S) (hx : S*(m-n) ≤ 2*δ*V*R) :
    (1-δ)*(m-n) ≤ 2*δ*V ∧ m-n ≤ 3*δ*V := by
  have hp := OrderedRing.mul_le_mul_of_nonneg_right hd hv
  have h : (1-δ)*(m-n) ≤ 2*δ*V := by
    by_cases hmn : 0 ≤ m-n
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hs hmn
      apply Classical.byContradiction
      intro hb
      have h₂ := OrderedRing.mul_lt_mul_of_pos_right
        (show 2*δ*V < (1-δ)*(m-n) by grind) hr
      grind
    · have h₁ := OrderedRing.mul_le_mul_of_nonneg_left
        (show m-n ≤ 0 by grind) (show 0 ≤ 1-δ by grind)
      grind
  refine ⟨h, ?_⟩
  by_cases hmn : 0 ≤ m-n
  · have := OrderedRing.mul_le_mul_of_nonneg_right hd3 hmn
    grind
  · grind

theorem change_weights {δ a V m n : F} (f g : Part F → F) (xs : List (Part F))
    (ok : ∀ z ∈ xs, window δ a f g z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < mass f xs)
    (hm : degree f xs = m*mass f xs) (hn : degree g xs = n*mass g xs)
    (hV : excess f m xs ≤ V*mass f xs) :
    ((1-δ)*(m-n) ≤ 2*δ*V ∧ m-n ≤ 3*δ*V) ∧
    ((1-δ)*(n-m) ≤ 2*δ*V ∧ n-m ≤ 3*δ*V) := by
  obtain ⟨h₁,h₂,h₃⟩ := aggregate f g m xs ok
  have := OrderedRing.mul_le_mul_of_nonneg_left hV hd
  rw [hm, hn] at h₂ h₃
  constructor <;> apply loss_bound hd hd3 hv hr h₁ <;> grind

def base (_ : Part F) : F := 1

theorem direct {δ V m n : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < mass base xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (hV : excess base m xs ≤ V*mass base xs) :
    (1-δ)*(m-n) ≤ 2*δ*V ∧ m-n ≤ 3*δ*V := by
  refine (change_weights (a := 1) base Part.w xs ?_ hd hd3 hv hr hm hn hV).1
  intro z hz
  obtain ⟨hrz,l,h⟩ := ok z hz
  unfold window base
  grind

-- Le sens inverse applique le même lemme aux poids réciproques,
-- renormalisés par 1−δ². Il ne faut pas inverser le signe de V.
theorem inverse {δ V m n : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < mass Part.w xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (hV : excess Part.w n xs ≤ V*mass Part.w xs) :
    (1-δ)*(m-n) ≤ 2*δ*V ∧ m-n ≤ 3*δ*V := by
  refine (change_weights (a := 1-δ*δ) Part.w base xs ?_ hd hd3 hv hr hn hm hV).2
  intro z hz
  obtain ⟨hrz,l,h⟩ := ok z hz
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-δ by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left l (show 0 ≤ 1+δ by grind)
  unfold window base
  grind

-- L'ancienne hypothèse ponctuelle fournit une borne pour le nouveau critère.
theorem of_ceiling {m B : F} (xs : List (Part F)) (hm : m ≤ B)
    (ok : ∀ z ∈ xs, 0 ≤ z.r ∧ z.d ≤ B*z.r) :
    excess base m xs ≤ (B-m)*mass base xs := by
  induction xs with
  | nil => simp only [mass, excess, total]; grind
  | cons z zs ih =>
    have h := ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    obtain ⟨hr, hd⟩ := ok z (List.mem_cons_self ..)
    have := OrderedRing.mul_le_mul_of_nonneg_right hm hr
    simp only [mass, excess, total, base] at h ⊢
    unfold pos at *
    split <;> grind

-- Les deux comparaisons de niveaux sont des entrées, en unités de L = log G.
omit [DecidableLE F] in
theorem passage {m n μ₀ μ₁ δ V L : F}
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : 2*n ≤ 2*μ₁ + 19*L)
    (hw : m-n ≤ 3*δ*V) :
    -2*μ₁ ≤ -2*μ₀ + 6*δ*V + 25*L := by grind

theorem direct_H1 {m n μ₀ μ₁ δ V L : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < mass base xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (hV : excess base m xs ≤ V*mass base xs)
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : 2*n ≤ 2*μ₁ + 19*L) :
    -2*μ₁ ≤ -2*μ₀ + 6*δ*V + 25*L :=
  passage h₀ h₁ (direct xs ok hd hd3 hv hr hm hn hV).2

-- Le remplacement par la dispersion de la cible est une hypothèse explicite.
theorem inverse_H1 {m n μ₀ μ₁ δ V L W : F} (xs : List (Part F))
    (ok : ∀ z ∈ xs, admissible δ z)
    (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1) (hv : 0 ≤ V) (hr : 0 < mass Part.w xs)
    (hm : degree base xs = m*mass base xs) (hn : degree Part.w xs = n*mass Part.w xs)
    (hV : excess Part.w n xs ≤ V*mass Part.w xs)
    (h₀ : μ₀ ≤ m + 3*L) (h₁ : 2*n ≤ 2*μ₁ + 19*L)
    (hl : 0 ≤ L) (hw : 2*V ≤ 2*W + 21*L) :
    -μ₁ ≤ -μ₀ + 3*δ*W + 23*L := by
  have h := passage h₀ h₁ (inverse xs ok hd hd3 hv hr hm hn hV).2
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hw hd
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hd3 hl
  grind

-- Contrôle numérique exact. Les deux multiplicateurs sont 9/10 et 11/10.
def sample : List (Part Rat) := [⟨1,99,9/10⟩, ⟨99,-99,11/10⟩]

theorem separation :
    mass base sample = 100 ∧ degree base sample = 0 ∧
    mass Part.w sample = (549:Rat)/5 ∧
    degree Part.w sample = (-11:Rat)/61 * mass Part.w sample ∧
    excess base 0 sample = (99:Rat)/100 * mass base sample ∧
    excess Part.w ((-11:Rat)/61) sample = (3025:Rat)/3721 * mass Part.w sample ∧
    (11:Rat)/61 ≤ 3*(1/10)*(3025/3721) ∧
    3*((1:Rat)/10)*(3025/3721) ≤ 3*(1/10)*(99/100) ∧
    3*((1:Rat)/10)*(99/100) ≤ 1 ∧ 1 < 3*((1:Rat)/10)*99 := by decide +kernel

#print axioms change_weights
#print axioms direct
#print axioms inverse
#print axioms of_ceiling
#print axioms passage
#print axioms direct_H1
#print axioms inverse_H1
#print axioms separation

end Cyrilumi.Transfert

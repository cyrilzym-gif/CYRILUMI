import CyrilumiDeuxSens
/-!
CYRILUMI · Des rangs aux moyennes par subdivision finie
Cyril Szymanski avec ChatGPT et Codex.

Les listes peuvent avoir des longueurs différentes et des valeurs répétées.
Chaque paire contient une pente et son poids. Dans l'application géométrique
une direction réelle du niveau i a pour poids 1 / dᵢ.
-/
open Std Lean.Grind
namespace Cyrilumi.Paliers

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

abbrev Profile (F : Type) := List (F × F)

def total (f : F → F) : Profile F → F
  | [] => 0
  | z :: zs => z.2 * f z.1 + total f zs

def mass (x : Profile F) := total (fun _ => 1) x
def avg (x : Profile F) := total (fun u => u) x
def above (x : Profile F) (s : F) := total (fun u => if s ≤ u then 1 else 0) x
def below (x : Profile F) (s : F) := total (fun u => if s ≤ u then 0 else 1) x
def gain (x : Profile F) (s : F) := total (fun u => if s ≤ u then u-s else 0) x
def defic (x : Profile F) (s : F) := total (fun u => if s ≤ u then 0 else s-u) x
def knots (x : Profile F) (p : F) := x.map (fun z => z.1 + p)

theorem split_mass (x : Profile F) (s : F) :
    above x s + below x s = mass x := by
  induction x with
  | nil => simp only [above, below, mass, total]; grind
  | cons z zs ih =>
    simp only [above, below, mass, total] at ih ⊢
    split <;> grind

theorem balance (x : Profile F) (s : F) :
    avg x = s * mass x + gain x s - defic x s := by
  induction x with
  | nil => simp only [avg, mass, gain, defic, total]; grind
  | cons z zs ih =>
    simp only [avg, mass, gain, defic, total] at ih ⊢
    split <;> grind

theorem gain_nonneg (x : Profile F) (s : F) (hw : ∀ z ∈ x, 0 ≤ z.2) :
    0 ≤ gain x s := by
  induction x with
  | nil => simp only [gain,total]; grind
  | cons z zs ih =>
    have h := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    have hz := hw z (List.mem_cons_self ..)
    have hv : 0 ≤ (if s ≤ z.1 then z.1-s else 0) := by split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hv hz
    simp only [gain, total] at h ⊢
    grind

omit [DecidableLE F] in
/-- Une liste quelconque de points suffit. Aucun tri ni dédoublonnage. -/
theorem subdivision (xs : List F) (f : F → F) (L R : F) (hle : L ≤ R)
    (step : ∀ l h : F, L ≤ l → l ≤ h → h ≤ R →
      (∀ z ∈ xs, z ≤ l ∨ h ≤ z) → f l ≤ f h) : f L ≤ f R := by
  induction xs generalizing L R with
  | nil => exact step L R (by grind) hle (by grind) (by simp)
  | cons z zs ih =>
    have short (l h : F) (hl : L ≤ l) (hh : l ≤ h) (hr : h ≤ R)
        (hz : z ≤ l ∨ h ≤ z) : f l ≤ f h := by
      apply ih l h hh
      intro u v hlu huv hvh avoid
      exact step u v (by grind) huv (by grind) (fun t ht => by
        rcases List.mem_cons.mp ht with he|he
        · subst t
          grind
        · exact avoid t he)
    by_cases hz : z ≤ L ∨ R ≤ z
    · exact short L R (by grind) hle (by grind) hz
    · have h1 := short L z (by grind) (by grind) (by grind) (by grind)
      have h2 := short z R (by grind) (by grind) (by grind) (by grind)
      grind

omit [DecidableLE F] in
theorem ends (xs : List F) (c : F) :
    ∃ L R : F, L ≤ c ∧ c ≤ R ∧ ∀ z ∈ xs, L ≤ z ∧ z ≤ R := by
  induction xs with
  | nil => exact ⟨c,c,by grind,by grind,by simp⟩
  | cons z zs ih =>
    obtain ⟨l,r,hl,hr,h⟩ := ih
    by_cases hz : z ≤ l
    · refine ⟨z,r,by grind,hr,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with he|he
      · grind
      · have := h u he
        grind
    by_cases hz' : r ≤ z
    · refine ⟨l,z,hl,by grind,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with he|he
      · grind
      · have := h u he
        grind
    exact ⟨l,r,hl,hr,fun u hu => by
      rcases List.mem_cons.mp hu with he|he
      · grind
      · exact h u he⟩

theorem at_ends (x : Profile F) (L R p : F)
    (h : ∀ z ∈ knots x p, L ≤ z ∧ z ≤ R) :
    gain x (R-p) = 0 ∧ defic x (L-p) = 0 := by
  induction x with
  | nil => simp [gain,defic,total]
  | cons z zs ih =>
    simp only [knots, List.map_cons] at h
    have hz := h _ (List.mem_cons_self ..)
    have ht := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [gain, defic, total] at ht ⊢
    constructor <;> split <;> grind

/-- Pour une pente égale à la borne supérieure, le gain décroît sur
l'intervalle entier. Le déficit ne commence à croître qu'après ce point. -/
theorem on_segment (x : Profile F) (p l h : F) (hl : l ≤ h)
    (avoid : ∀ z ∈ knots x p, z ≤ l ∨ h ≤ z) :
    gain x (l-p) - gain x (h-p) = (h-l)*above x (h-p) ∧
    defic x (h-p) - defic x (l-p) = (h-l)*below x (h-p) := by
  induction x with
  | nil => simp only [gain,defic,above,below,total]; grind
  | cons z zs ih =>
    simp only [knots, List.map_cons] at avoid
    have hz := avoid _ (List.mem_cons_self ..)
    have ht := ih (fun u hu => avoid u (List.mem_cons_of_mem _ hu))
    simp only [gain,defic,above,below,total] at ht ⊢
    by_cases hl' : l-p ≤ z.1 <;> by_cases hh' : h-p ≤ z.1 <;>
      simp only [hl',hh',if_true,if_false] <;> grind

theorem compare_gain (x y : Profile F) (p q u v c : F)
    (hc : ∀ t : F, u * above x (t-p) ≤ v * above y (t-q)) :
    u * gain x (c-p) ≤ v * gain y (c-q) := by
  let bs := knots x p ++ knots y q
  let f (t : F) := u * gain x (t-p) - v * gain y (t-q)
  obtain ⟨L,R,_,hR,h⟩ := ends bs c
  have hx := at_ends x L R p (fun z hz => h z (List.mem_append.mpr (Or.inl hz)))
  have hy := at_ends y L R q (fun z hz => h z (List.mem_append.mpr (Or.inr hz)))
  have step (l r : F) (_ : c ≤ l) (hlr : l ≤ r) (_ : r ≤ R)
      (avoid : ∀ z ∈ bs, z ≤ l ∨ r ≤ z) : f l ≤ f r := by
    have ax := (on_segment x p l r hlr
      (fun z hz => avoid z (List.mem_append.mpr (Or.inl hz)))).1
    have ay := (on_segment y q l r hlr
      (fun z hz => avoid z (List.mem_append.mpr (Or.inr hz)))).1
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left (hc r) (show 0 ≤ r-l by grind)
    have h1 := congrArg (fun w : F => u*w) ax
    have h2 := congrArg (fun w : F => v*w) ay
    unfold f
    grind
  have hr := subdivision bs f c R hR step
  unfold f at hr
  rw [hx.1,hy.1] at hr
  grind

theorem compare_defic (x y : Profile F) (p q u v c : F)
    (hc : ∀ t : F, u * below x (t-p) ≤ v * below y (t-q)) :
    u * defic x (c-p) ≤ v * defic y (c-q) := by
  let bs := knots x p ++ knots y q
  let f (t : F) := v * defic y (t-q) - u * defic x (t-p)
  obtain ⟨L,R,hL,_,h⟩ := ends bs c
  have hx := at_ends x L R p (fun z hz => h z (List.mem_append.mpr (Or.inl hz)))
  have hy := at_ends y L R q (fun z hz => h z (List.mem_append.mpr (Or.inr hz)))
  have step (l r : F) (_ : L ≤ l) (hlr : l ≤ r) (_ : r ≤ c)
      (avoid : ∀ z ∈ bs, z ≤ l ∨ r ≤ z) : f l ≤ f r := by
    have ax := (on_segment x p l r hlr
      (fun z hz => avoid z (List.mem_append.mpr (Or.inl hz)))).2
    have ay := (on_segment y q l r hlr
      (fun z hz => avoid z (List.mem_append.mpr (Or.inr hz)))).2
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left (hc r) (show 0 ≤ r-l by grind)
    have h1 := congrArg (fun w : F => u*w) ax
    have h2 := congrArg (fun w : F => v*w) ay
    unfold f
    grind
  have hr := subdivision bs f L c hL step
  unfold f at hr
  rw [hx.2,hy.2] at hr
  grind

theorem unit_balance {x : Profile F} (hm : mass x = 1) (c : F) :
    avg x = c + gain x c - defic x c := by
  have h := balance x c
  rw [hm] at h
  grind

/-- Trois comparaisons de rang pondéré, aucune somme de dépassements à
fournir en dehors de la borne arithmétique relative au niveau de base. -/
theorem from_counts (x y : Profile F) {a b k p δ H J c Q Λ : F}
    (mx : mass x = 1) (my : mass y = 1) (wx : ∀ z ∈ x, 0 ≤ z.2)
    (hk : 0 < k) (hp : 0 ≤ p) (hd : 0 ≤ δ) (hd3 : 3*δ ≤ 1)
    (hmin : (1-δ)*p ≤ a) (hmax : b ≤ (1+δ)*p) (hak : a ≤ k) (hkb : k ≤ b)
    (hi : ∀ t, a * above x t ≤ k * above y (t-H))
    (lo : ∀ t, k * below y (t-H) ≤ b * below x t)
    (ret : ∀ t, k * above y (t+J) ≤ b * above x t)
    (hq : 0 ≤ Q) (hc : c-avg x ≤ Q)
    (hH : H ≤ 4*Λ) (hQ : 3*δ*Q ≤ 1) (hE : 3*δ*gain x c ≤ 24*Λ) :
    -avg y ≤ -avg x + 1 + 28*Λ ∧ gain y (c+J) ≤ 2*gain x c := by
  have z (t : F) : t-0 = t := by grind
  have u (t : F) : t-(-J) = t+J := by grind
  have h1 := compare_gain x y 0 H a k c (fun t => by rw [z]; exact hi t)
  have h2 := compare_defic y x H 0 k b c (fun t => by rw [z]; exact lo t)
  have h3 := compare_gain y x (-J) 0 k b c (fun t => by rw [z,u]; exact ret t)
  rw [z] at h1 h2 h3
  rw [u] at h3
  exact Cyrilumi.DeuxSens.two_bounds hk hp hd hd3 hmin hmax hak hkb
    (unit_balance mx c) (unit_balance my (c-H)) h1 h2 h3
    (gain_nonneg x c wx) hq hc hH hQ hE

#print axioms split_mass
#print axioms balance
#print axioms gain_nonneg
#print axioms subdivision
#print axioms ends
#print axioms at_ends
#print axioms on_segment
#print axioms compare_gain
#print axioms compare_defic
#print axioms from_counts
end Cyrilumi.Paliers

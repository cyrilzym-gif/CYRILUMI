import CyrilumiPaliers

/-!
CYRILUMI · Compensation du coût de H9 par le terme conservé dans H1
Cyril Szymanski avec ChatGPT et Codex. L'interpolation reprend le calcul
de twinheterodox. Le paramètre de recentrage est déplacé du montant
que l'on peut retrancher dans l'inégalité de division.
-/

open Std Lean.Grind
namespace Cyrilumi.Paliers
variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] [DecidableLE F]

theorem defic_nonneg (x : Profile F) (s : F) (hw : ∀ z ∈ x, 0 ≤ z.2) :
    0 ≤ defic x s := by
  induction x with
  | nil => simp only [defic,total]; grind
  | cons z zs ih =>
    have h := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    have hz := hw z (List.mem_cons_self ..)
    have hv : 0 ≤ (if s ≤ z.1 then 0 else s-z.1) := by split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hv hz
    simp only [defic, total] at h ⊢
    grind

theorem below_one (x : Profile F) (s : F) (hw : ∀ z ∈ x, 0 ≤ z.2)
    (hm : mass x = 1) : below x s ≤ 1 := by
  have ha (u : Profile F) (hu : ∀ z ∈ u, 0 ≤ z.2) : 0 ≤ above u s := by
    induction u with
    | nil => simp only [above,total]; grind
    | cons z zs ih =>
      have h := ih (fun v hv => hu v (List.mem_cons_of_mem _ hv))
      have hz := hu z (List.mem_cons_self ..)
      simp only [above,total] at h ⊢
      split <;> grind
  have h1 := ha x hw
  have h2 := split_mass x s
  grind

theorem defic_mono (x : Profile F) (hw : ∀ z ∈ x, 0 ≤ z.2)
    {s t : F} (hle : s ≤ t) : defic x s ≤ defic x t := by
  induction x with
  | nil => simp [defic,total]
  | cons z zs ih =>
    have h := ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))
    have hz := hw z (List.mem_cons_self ..)
    have hh : (if s ≤ z.1 then 0 else s-z.1) ≤ (if t ≤ z.1 then 0 else t-z.1) := by
      split <;> split <;> grind
    have := OrderedRing.mul_le_mul_of_nonneg_left hh hz
    simp only [defic,total] at h ⊢
    grind

theorem capped (x : Profile F) (s : F) (h : ∀ z ∈ x, z.1 ≤ s) : gain x s = 0 := by
  induction x with
  | nil => simp [gain,total]
  | cons z zs ih =>
    have hh := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    have hz := h z (List.mem_cons_self ..)
    simp only [gain,total] at hh ⊢
    split <;> grind

/-- L'inégalité H1 garde le gain de l'arrivée. Il n'y a pas de famille
de retour ni de minoration de rang parmi les hypothèses. -/
theorem retain (x y : Profile F) {β c H Q : F}
    (mx : mass x = 1) (my : mass y = 1)
    (lo : ∀ t, below y (t-H) ≤ (1+β)*below x t)
    (hb : 0 ≤ β) (hq : c-avg x ≤ Q) :
    -avg y + gain y (c-H) ≤ -avg x + H + β*Q + (1+β)*gain x c := by
  have h := compare_defic y x H 0 1 (1+β) c
    (fun t => by have := lo t; rw [show t-0 = t by grind]; grind)
  rw [show c-0 = c by grind] at h
  have hq' := OrderedRing.mul_le_mul_of_nonneg_left hq hb
  have m0 := unit_balance mx c
  have m1 := unit_balance my (c-H)
  have he : defic x c = c + gain x c - avg x := by grind
  have hp := congrArg (fun t : F => (1+β)*t) he
  grind

/-- Intégration de la comparaison des fréquences sous un plafond.
Le seuil gauche peut être un point de saut. -/
theorem interval_low (x y : Profile F) {A B C l r : F} (hle : l ≤ r)
    (h : ∀ t, l < t → t ≤ r → A*below y t ≤ B + C*below x t) :
    A*(defic y r-defic y l) ≤ B*(r-l) + C*(defic x r-defic x l) := by
  let bs := knots x 0 ++ knots y 0
  let f (t : F) := B*t + C*defic x t - A*defic y t
  have step (u v : F) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r)
      (avoid : ∀ z ∈ bs, z ≤ u ∨ v ≤ z) : f u ≤ f v := by
    by_cases he : u = v
    · grind
    have ax := (on_segment x 0 u v huv
      (fun z hz => avoid z (List.mem_append.mpr (Or.inl hz)))).2
    have ay := (on_segment y 0 u v huv
      (fun z hz => avoid z (List.mem_append.mpr (Or.inr hz)))).2
    rw [show v-0 = v by grind, show u-0 = u by grind] at ax ay
    have hx := congrArg (fun t : F => C*t) ax
    have hy := congrArg (fun t : F => A*t) ay
    have hm := OrderedRing.mul_le_mul_of_nonneg_left (h v (by grind) hv) (show 0 ≤ v-u by grind)
    unfold f
    grind
  have hh := subdivision bs f l r hle step
  unfold f at hh
  grind

/-- q est l'ancien plancher. La comparaison de rang est obtenue après
recentrage en q+z. Seul l'intervalle ouvert à gauche est utilisé. -/
theorem compensate (x y : Profile F) {q z U R η : F}
    (mx : mass x = 1) (my : mass y = 1)
    (wx : ∀ e ∈ x, 0 ≤ e.2) (wy : ∀ e ∈ y, 0 ≤ e.2)
    (hu : 0 ≤ U) (hr : 0 < R)
    (mean : avg x = q+z) (top : ∀ e ∈ x, e.1 ≤ q+z+U)
    (rank : ∀ t, q+z-R < t → t ≤ q+z+U → below y t ≤ η+8*below x t)
    (paid : defic y (q+z-R) ≤ z) :
    (U+R)*(q-avg y-η*R) ≤ 8*R*U := by
  have hi (t : F) (ht : q+z-R < t) (ht' : t ≤ q+z+U) :
      (U+R)*below y t ≤ U+R*η + 8*R*below x t := by
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left (below_one y t wy my) hu
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left (rank t ht ht') (show 0 ≤ R by grind)
    grind
  have low := interval_low x y (show q+z-R ≤ q+z+U by grind) hi
  have hL := OrderedRing.mul_le_mul_of_nonneg_left (defic_nonneg x (q+z-R) wx)
    (show 0 ≤ 8*R by grind)
  have hx : defic x (q+z+U) = U := by
    have h1 := unit_balance mx (q+z+U)
    have h2 := capped x (q+z+U) top
    grind
  have hy : q+z+U-avg y ≤ defic y (q+z+U) := by
    have h1 := unit_balance my (q+z+U)
    have h2 := gain_nonneg y (q+z+U) wy
    grind
  have hz := OrderedRing.mul_le_mul_of_nonneg_left
    (show q+U-avg y ≤ defic y (q+z+U)-defic y (q+z-R) by grind)
    (show 0 ≤ U+R by grind)
  rw [hx] at low
  grind

theorem cancel_dual (x y : Profile F) {q d U R η : F}
    (mx : mass x = 1) (my : mass y = 1)
    (wx : ∀ e ∈ x, 0 ≤ e.2) (wy : ∀ e ∈ y, 0 ≤ e.2)
    (hu : 0 ≤ U) (hr : 0 < R)
    (mean : avg x = q+defic y d) (top : ∀ e ∈ x, e.1 ≤ avg x+U)
    (rank : ∀ t, avg x-R < t → t ≤ avg x+U → below y t ≤ η+8*below x t)
    (cut : avg x-R ≤ d) :
    (U+R)*(q-avg y-η*R) ≤ 8*R*U := by
  rw [mean] at cut top rank
  exact compensate x y mx my wx wy hu hr mean top rank (defic_mono y wy cut)

omit [DecidableLE F] in
theorem reach {q k T H W R : F} (h : q ≤ k+4*W) (ht : T ≤ W)
    (hh : 0 ≤ H) (hw : 5*W ≤ R) : q-R ≤ H-(T-k) := by grind

omit [DecidableLE F] in
theorem pass_credit {m₀ m₁ v E β Q H Λ : F}
    (h : -m₁+v ≤ -m₀+H+β*Q+(1+β)*E)
    (hh : H ≤ 4*Λ) (hb : β*Q ≤ 1) (he : (1+β)*E ≤ 24*Λ) :
    -m₁+v ≤ -m₀+1+28*Λ := by grind

#print axioms defic_nonneg
#print axioms below_one
#print axioms defic_mono
#print axioms capped
#print axioms retain
#print axioms interval_low
#print axioms compensate
#print axioms cancel_dual
#print axioms reach
#print axioms pass_credit
end Cyrilumi.Paliers

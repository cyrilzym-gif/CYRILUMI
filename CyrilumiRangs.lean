import Init

/-!
CYRILUMI | 25 décembre 2026 | Vérification finie de deux profils.
Code produit par ChatGPT et Codex pour Cyril Szymanski. Lean 4.33.1.
Il ne s'agit pas de réseaux arithmétiques. Les listes sont en ordre décroissant.
Les nombres vérifiés sont entiers. On travaille sur les sommes avant division.
-/

namespace CyrilumiRangs
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def A : List Int := List.replicate 3 10 ++ List.replicate 18 2 ++ List.replicate 3 (-22)
def B : List Int := List.replicate 3 10 ++ List.replicate 13 7 ++
  List.replicate 5 (-11) ++ List.replicate 3 (-22)
def X : List Int := 24 :: List.replicate 11 0
def Y (s : List Int) := s.map (fun x => 26 - x)
def upper (s : List Int) (n : Nat) : Int := (s.take n).sum
def lower (s : List Int) (n : Nat) : Int := upper s.reverse n
def lossSum (s : List Int) (n : Nat) : Int := 24 * (n : Int) - lower s n
def above (s : List Int) (t : Int) : Nat := (s.filter (fun x => decide (x > t))).length

def descending : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: xs => decide (a ≥ b) && descending (b :: xs)

theorem sizes : A.length = 24 ∧ B.length = 24 ∧ A.sum = 0 ∧ B.sum = 0 ∧
    descending A = true ∧ descending B = true := by decide

theorem same_large :
    [21,22,23,24].map (upper A) = [66,44,22,0] ∧
    [21,22,23,24].map (upper B) = [66,44,22,0] ∧
    [21,22,23,24].map (lower A) = [-30,-20,-10,0] ∧
    [21,22,23,24].map (lower B) = [-30,-20,-10,0] := by decide

theorem test_differs :
    lossSum A 9 = 270 ∧ lossSum B 9 = 330 ∧
    lossSum A 9 ≤ 9 * 30 ∧ 9 * 30 < lossSum B 9 ∧
    lossSum A 24 = 24 * 24 ∧ lossSum B 24 = 24 * 24 ∧
    lossSum A 1 = 46 ∧ lossSum B 1 = 46 := by decide

/-- Pour t dans [0,24), 1/3 + 8/12 = 1. Dès t = 24, la proportion
de Y > t ne peut qu'être plus faible qu'en 24. Ces comptes suffisent. -/
theorem rank_data :
    X.length = 12 ∧ X.sum = 12 * 2 ∧ above X 0 = 1 ∧ above X 23 = 1 ∧
    above X 24 = 0 ∧ above (Y A) 24 = 3 ∧ above (Y B) 24 = 8 ∧
    above (Y A) 0 = 24 ∧ above (Y B) 0 = 24 := by decide

#print axioms sizes
#print axioms same_large
#print axioms test_differs
#print axioms rank_data
end CyrilumiRangs

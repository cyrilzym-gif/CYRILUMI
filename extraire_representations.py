"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Reconstitue PassageRepresentations.lean dans le répertoire courant à partir
de deux modules de la formalisation Alpöge et Claude, révision ab0b7522 de
leanprover-community/riemann-hypothesis. Les sources doivent déjà être locales.
Lancer python -B extraire_representations.py /chemin/vers/riemann-hypothesis/src
Ajouter --check pour comparer sans écrire. Aucune invocation de Lean.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re


TARGET = Path("PassageRepresentations.lean")
BLOCKS = (
    (
        "-- [Extrait 1 : caractères entiers]",
        "Formalism.LocalToGlobal.IndefiniteReal.CxPassA", 21, 36,
        "05cfcb31ce9e4549a4cd4387a1b15741e3f4b7517a91f92330c6b7cc3f48803c",
        "8a2898d77439af6b38a26585b85853fb9c95b2c7b47cdcec5b7096d55c10f662",
    ),
    (
        "-- [Extrait 2 : algèbre de groupe]",
        "Development.AbelianVarietyTheory.Proofs.DivisorProofs.ExistsGoodFamilyGivenCharactersMultiplicityOne",
        12, 71,
        "6f2a4b4fcf33fbfde6851654978089e2b5f2a3a06eb378fda3cf75e04bccf1f6",
        "bea6d4c5cf0c9ebb62d4845b90c332e2b7227d237af2dae91cbfcd62f3023e81",
    ),
)
EXPECTED = "c791e80005a22b611375b4c60b12cc3c676d8e66832c1e369c449685d593a07f"


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def excerpts(read):
    for marker, module, start, stop, full_hash, excerpt_hash in BLOCKS:
        text = read(module)
        if digest(text) != full_hash:
            raise ValueError(f"Source différente pour {module}")
        lines = text.splitlines()
        if not (1 <= start <= stop <= len(lines)):
            raise ValueError(f"Plage incorrecte pour {module}")
        body = "\n".join(lines[start - 1:stop])
        if digest(body) != excerpt_hash:
            raise ValueError(f"Extrait différent pour {module}, lignes {start}–{stop}")
        yield marker, body


def render(read):
    lean = TEMPLATE
    for marker, body in excerpts(read):
        if lean.count(marker) != 1 or body in lean:
            raise ValueError(f"Emplacement incorrect pour {marker}")
        lean = lean.replace(marker, body)
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", lean):
        raise ValueError("Déclaration ou preuve à contrôler.")
    if digest(lean) != EXPECTED:
        raise ValueError("Empreinte finale différente de celle du raccord de référence.")
    return lean


def save(lean, check=False):
    data = lean.encode("utf-8")
    if TARGET.exists():
        if TARGET.read_bytes() != data:
            raise FileExistsError(f"{TARGET} existe déjà avec un autre contenu.")
    elif check:
        raise FileNotFoundError(TARGET)
    else:
        with TARGET.open("xb") as stream:
            stream.write(data)
    print(TARGET.name, len(lean.splitlines()), "lignes", sha256(TARGET.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="répertoire qui contient Formalism et Development")
    parser.add_argument("--check", action="store_true", help="contrôler un fichier existant sans l'écrire")
    args = parser.parse_args()

    def read(module):
        path = args.src.joinpath(*module.split(".")).with_suffix(".lean")
        return path.read_text(encoding="utf-8")

    save(render(read), check=args.check)


TEMPLATE = r"""import CyrilumiCotes
import Formalism.SharpRestriction.Divisibility.PrimeDegreeVariant
import Formalism.LocalToGlobal.IndefiniteReal.IndefiniteEpsilonOperator

/-!
CYRILUMI · Passage des multiplicités résiduelles et des réseaux à SideMaps
Cyril Szymanski avec ChatGPT et Codex, 25 décembre 2026.

Formalisation d'Alpöge et Claude, leanprover-community/riemann-hypothesis,
révision ab0b7522. Les deux premiers blocs isolent des lemmes amont.
Chemins relatifs à src/, empreintes SHA-256 des modules complets en UTF-8 LF.

* Formalism/LocalToGlobal/IndefiniteReal/CxPassA.lean, lignes 21–36.
* Development/AbelianVarietyTheory/Proofs/DivisorProofs/
  ExistsGoodFamilyGivenCharactersMultiplicityOne.lean, lignes 12–71.
* Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean, lignes
  1055–1078 et 1154–1244, fournit le contrôle des multiplicités par produit.
* Formalism/LocalToGlobal/Divisibility/EigenvalueSumLeClosedOf.lean,
  lignes 126–154, fournit le calcul du budget avec les deux premiers.
* Formalism/LocalToGlobal/IndefiniteReal/RowGSurj.lean, lignes 159–166
  et 200 et suivantes, fournit le modèle de la moyenne locale.
* Les deux identifications par φ reprennent les champs de HLatTie dans
  Formalism/LocalToGlobal/Divisibility/RowSideTie.lean, lignes 19–25.

La preuve de transport ci-dessous ne suppose ni IndefCoreR ni LinkDIV.
Elle suppose encore les facteurs locaux de multiplicité, les étiquettes
admissibles, la taille des premiers et les identifications géométriques.
La seule borne des constantes de norme et d'indice par la taille du groupe
ne garantit pas les égalités précises avec les cardinaux des sous-groupes.
-/

noncomputable section
namespace Cyrilumi.Cotes.Representations
open NumberField

namespace Integral
variable {K : Type} [Field K] [NumberField K] {G : Type} [Group G] [Fintype G]
    {U : Type} [AddCommGroup U] [Module K U]

-- CxPassA L21–36 · SHA-256 05cfcb31ce9e4549a4cd4387a1b15741e3f4b7517a91f92330c6b7cc3f48803c
-- [Extrait 1 : caractères entiers]

end Integral

namespace Algebra
-- ExistsGoodFamilyGivenCharactersMultiplicityOne L12–71
-- SHA-256 6f2a4b4fcf33fbfde6851654978089e2b5f2a3a06eb378fda3cf75e04bccf1f6
-- [Extrait 2 : algèbre de groupe]

end Algebra

open Module Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.PrimeDegreeVariant (Prov GoodSet adm3_alt LocalMultiplicityFactor
  LevelRatioBound latticeChain_succ_of_partial frg nbar nbar_pos card_tie)
open Formalism.IndefR.TransferLatticeStatement Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.IndefiniteEpsilonOperator (epOp nOf)
open Formalism.HermitianLatticesTheory (majAt)
open Formalism.L2.Indef Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Cyrilumi.Blocs Cyrilumi.QuotientHN
open scoped Matrix

section Characters
variable {K G : Type} [Field K] [Group G] [Fintype G]

theorem good_of_set (T : GoodSet K G) : IsGood T.tau :=
  ⟨fun _ => inferInstance,
   fun s U hU => Algebra.irr_of_surj (T.tau s) (T.irr s) U hU,
   fun s f hf => Algebra.scalar_of_surj (T.tau s) (T.irr s) f hf,
   fun _ _ h => T.inj h⟩

theorem count_lift [NumberField K] (T : GoodSet K G) (P : PrimeDegreeVariant.Pair K G)
    (χ : P.H →* (𝓞 K)ˣ)
    (hχ : ∀ h, (((χ h : (𝓞 K)ˣ) : 𝓞 K) : K) = ((P.chi h : Kˣ) : K)) (s : T.S) :
    nS (T.tau s) P.H χ = PrimeDegreeVariant.nS T P s := by
  letI : Fintype P.H := Fintype.ofFinite P.H
  exact (Integral.nOf_eq_nS (T.tau s) P.H P.chi χ hχ).symm.trans
    (Algebra.nOf_eq_nS T P.H P.chi s)

end Characters

section Budget
variable {K : Type} [Field K] [NumberField K] [StarRing K]
    {Bs : DefBase K} {Df : DefSide Bs} {N : IndefNum Bs} {P : IndefSide Df N}

set_option maxHeartbeats 8000000 in
/-- Les majorants usuels des places suffisent à dominer la réserve exacte.
La translation par la moyenne logarithmique s'annule dans ce calcul. -/
theorem reserve_le_of_places (b : BasePlaces P) {T₀ Λ Q LG E3 : ℝ} (E2 : Bs.J → ℝ)
    (gy : Place K → ℝ) (η : Place K → Bs.J → ℝ)
    (hi : ∀ y ∈ b.Sy, (vw y (Df.Gm b.eb (P.μ y) y) : ℝ) ≤ (P.D : ℝ) * gy y)
    (hLG : ∑ y ∈ b.Sy, lw y * gy y ≤ LG)
    (hiv : ∀ y ∈ P.Tw, ∀ j, (jw (Df.HT j (P.μ y)) y (Df.Tl j (P.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * N.J0 (P.μ y) y j) * (P.D : ℝ) + η y j)
    (hE2 : ∀ j, ∑ y ∈ P.Tw, lw y * η y j / (P.D : ℝ) ≤ E2 j)
    (hE3 : ∑ y ∈ b.Sy, lw y * (2 / ellw y ^ 2) ≤ E3)
    (hQ : 1 ≤ Q)
    (hroom : (∑ j, N.l3 j) + 2 * (∑ j, ∑ y ∈ P.Tw, lw y * ((ramw y : ℝ) * N.F0 y j)) +
      LG + (∑ j, (N.E1 j + E2 j)) + E3 + T₀ + 28*Λ ≤ Q) :
    reserveFor b (T₀ - kMean P.κ) Λ ≤ Q := by
  have hd : 0 < (P.D : ℝ) := by exact_mod_cast P.toIndefRows.D_pos
  have hg : b.gramSum ≤ LG := by
    unfold BasePlaces.gramSum
    refine le_trans (Finset.sum_le_sum ?_) hLG
    intro y hy
    refine mul_le_mul_of_nonneg_left ?_ (lw_nonneg' y)
    unfold BasePlaces.gramValue
    rw [div_le_iff₀ hd, mul_comm (gy y)]
    exact hi y hy
  have he (j : Bs.J) : BasePlaces.errorAt P j ≤ E2 j := by
    unfold BasePlaces.errorAt
    refine le_trans (Finset.sum_le_sum ?_) (hE2 j)
    intro y hy
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (lw_nonneg' y)) hd.le
    unfold BasePlaces.residual
    linarith only [hiv y hy j]
  have hs : (∑ j, (N.E1 j + BasePlaces.errorAt P j)) ≤ ∑ j, (N.E1 j + E2 j) :=
    Finset.sum_le_sum fun j _ => add_le_add le_rfl (he j)
  have hr : b.ramSum ≤ E3 := hE3
  unfold reserveFor
  apply max_le hQ
  unfold BasePlaces.ceiling
  linarith only [hg, hs, hr, hroom]
end Budget

-- Même instance locale que PrimeDegreeVariant.lean, lignes 555–560.
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.finiteLevelGroupFintype

section Multiplicities
variable {D : D7} {X : BaseLevelRowSide D}

/-- Une même condition sur les deux premiers suffit au contrôle du produit
local et à celui du coût 3δQ. Le facteur 8 est celui du lemme des points. -/
theorem scale_and_levels (D : D7) {Q : ℝ} (hQ : 1 ≤ Q)
    (hg : 24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ)) :
    LevelRatioBound D ∧ 0 ≤ 8 * frg D ∧ 3 * (8 * frg D) * Q ≤ 1 := by
  have h4 : 4 * (D.R.f : ℝ) * D.R.r ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
    refine le_trans ?_ hg
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hQ)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hp : (0 : ℝ) < ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_min (D.host.g_prime 0).pos (D.host.g_prime 1).pos)
  refine ⟨by unfold LevelRatioBound; exact_mod_cast h4, by unfold frg; positivity, ?_⟩
  let g : ℝ := ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ)
  have hδ : 3 * (8 * frg D) * Q = (24 * (D.R.f : ℝ) * D.R.r * Q) / g := by
    unfold frg g
    ring
  rw [hδ, div_le_one hp]
  exact hg

set_option maxHeartbeats 8000000 in
theorem multiplicities (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (lev : LevelRatioBound D) (χ₀ : Y.P0.H →* (𝓞 D.what₂.LL)ˣ)
    (χ : Y.Ps.H →* (𝓞 D.what₂.LL)ˣ)
    (hχ₀ : ∀ a, (((χ₀ a : (𝓞 D.what₂.LL)ˣ) : 𝓞 D.what₂.LL) : D.what₂.LL) =
      ((Y.P0.chi a : (D.what₂.LL)ˣ) : D.what₂.LL))
    (hχ : ∀ a, (((χ a : (𝓞 D.what₂.LL)ˣ) : 𝓞 D.what₂.LL) : D.what₂.LL) =
      ((Y.Ps.chi a : (D.what₂.LL)ˣ) : D.what₂.LL)) :
    M1 Y.T.tau Y.P0.H χ₀ ∧ ∀ s,
      (1 - 8 * frg D) * nbar D ≤ (nS (Y.T.tau s) Y.Ps.H χ : ℝ) ∧
      (nS (Y.T.tau s) Y.Ps.H χ : ℝ) ≤ (1 + 8 * frg D) * nbar D := by
  obtain ⟨lab, ht, ha⟩ := labs
  have hp := latticeChain_succ_of_partial Y 8 le_rfl fac lev lab ht
  constructor
  · intro s
    rw [count_lift Y.T Y.P0 χ₀ hχ₀ s]
    exact (hp s (ha s)).1
  · intro s
    rw [count_lift Y.T Y.Ps χ hχ s]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hp s (ha s)).2
    constructor <;> linarith only [hlo, hhi]
end Multiplicities

section Gluing
variable {K : Type} [Field K] [NumberField K] [StarRing K]
    {G : Type} [Group G] [Fintype G] {Bs : DefBase K} {Dt Dg : DefSide Bs}

set_option maxHeartbeats 8000000 in
/-- La moitié du recollement utile à l'arrivée. Une moyenne locale en chaque
place donne un antécédent global unique par injectivité. Les dénominateurs
peuvent dépendre de la place. -/
theorem target_of_averages (R : IndefData Dt) (Z : IndefData Dg)
    (ρ : Representation K G (Fin Z.D → K)) (H : Subgroup G) (ψ : H →* Kˣ)
    (I : (Fin R.D → K) →ₗ[K] (Fin Z.D → K)) (hi : Function.Injective I)
    (hr : LinearMap.range I = LinearMap.range (epOp ρ ⟨H, ψ⟩))
    (Jt : ∀ w : Place K, Matrix (Fin (Dg.dQ (Z.μ w))) (Fin (Dt.dQ (R.μ w))) K)
    (hjt : ∀ w y, I (R.ι (R.μ w) *ᵥ y) = Z.ι (Z.μ w) *ᵥ (Jt w *ᵥ y))
    (havg : ∀ w, ∀ x ∈ Dg.abelian₂ (Z.μ w), ∃ y ∈ Dt.abelian₂ (R.μ w),
      (Nat.card H : K) • epOp ρ ⟨H, ψ⟩ (Z.ι (Z.μ w) *ᵥ x) =
        Z.ι (Z.μ w) *ᵥ (Jt w *ᵥ y)) :
    ∀ z ∈ Z.RR, z ∈ LinearMap.range (epOp ρ ⟨H, ψ⟩) →
      ∃ y ∈ R.RR, I y = (Nat.card H : 𝓞 K) • z := by
  intro z hz hp
  have he : epOp ρ ⟨H, ψ⟩ z = z := by
    obtain ⟨χ, hχ⟩ := liftChar K H ψ
    rw [Integral.epOp_eq_epP ρ H ψ χ hχ] at hp ⊢
    obtain ⟨v, rfl⟩ := hp
    have hP : IdemP := idemP_of charFacts
    exact LinearMap.congr_fun (((hP K G (Fin Z.D → K) ρ).2 H χ).1) v
  obtain ⟨u, hu⟩ := (show z ∈ LinearMap.range I by rw [hr]; exact hp)
  let A (w : Place K) := matLat (Z.ι (Z.μ w)) (Dg.abelian₂ (Z.μ w))
  let B (w : Place K) := matLat (R.ι (R.μ w)) (Dt.abelian₂ (R.μ w))
  refine ⟨(Nat.card H : K) • u, (glue_iff B _).mpr ?_, ?_⟩
  · intro w
    obtain ⟨c, hc, hcz⟩ := (glue_iff A z).mp hz w
    obtain ⟨y, hy, hv⟩ := avg_image (Z.ι (Z.μ w)) (Dg.abelian₂ (Z.μ w))
      (R.ι (R.μ w)) (Dt.abelian₂ (R.μ w)) I (epOp ρ ⟨H, ψ⟩)
      (Jt w) (Nat.card H : K) (hjt w) (havg w) _ hcz
    have hcy : c • ((Nat.card H : K) • u) = y := by
      apply hi
      rw [map_smul, map_smul, hu, hv, map_smul, he, smul_comm c (Nat.card H : K)]
    exact ⟨c, hc, hcy.symm ▸ hy⟩
  · rw [map_smul, hu, ← IsScalarTower.algebraMap_smul K (Nat.card H : 𝓞 K) z, map_natCast]

end Gluing

section Coordinates
variable {D : D7} {X : BaseLevelRowSide D}
    {Bs : DefBase D.what₂.LL} {Df Dt : DefSide Bs} {N : IndefNum Bs} {P : IndefSide Df N}
    {Z ξ : Type} [AddCommGroup Z] [Module D.what₂.LL Z] [Module (𝓞 D.what₂.LL) Z]
    [IsScalarTower (𝓞 D.what₂.LL) D.what₂.LL Z] [Fintype ξ] [DecidableEq ξ]

local notation "K₀" => D.what₂.LL
local notation "G₀" => G0g D.nd

set_option maxHeartbeats 16000000 in
/-- Les trois choix fixés par D sont le nombre moyen de copies, le taux
de dispersion et le logarithme du cardinal du groupe. Les données de
représentation et le transport du réseau de coordonnées restent explicites. -/
theorem side_maps_of_levels (Y : Prov D X) (labs : adm3_alt Y) (fac : LocalMultiplicityFactor Y)
    (q Q : ℝ) (hq : 1 ≤ q) (hroom : q ≤ Q)
    (hg : 24 * (D.R.f : ℝ) * D.R.r * Q ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ))
    (u : Basis ξ K₀ Z) (U : InfinitePlace K₀ → Matrix ξ ξ ℂ) (M : Submodule (𝓞 K₀) Z)
    (ρ : Representation K₀ G₀ Z) (hgood : eGood Y.T.tau ρ = LinearMap.id)
    (hU : ∀ v, IsUnit (U v).det) (hun : IsUnitaryRep u U ρ)
    (hst : ∀ g, ∀ z ∈ M, ρ g z ∈ M)
    (J : (Fin P.D → K₀) →ₗ[K₀] Z) (hj : Function.Injective J)
    (hr0 : LinearMap.range J = LinearMap.range (epOp ρ ⟨Y.P0.H, Y.P0.chi⟩))
    (hsub : ∀ x ∈ P.RR, J x ∈ M)
    (hm0 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin P.D)) P.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.P0.H : ℝ)) U) v (J x) (J y))
    (R : IndefData Dt) (φ : (Fin R.D → K₀) ≃ₗ[K₀] D.div.RR.V)
    (hlat : D.div.RR.L = R.RR.map (φ.toLinearMap.restrictScalars (𝓞 K₀)))
    (hmetric : ∀ v x y, majAt D.div.RR.b D.div.RR.X v (φ x) (φ y) =
      majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y)
    (J₁ : (Fin R.D → K₀) →ₗ[K₀] Z) (hj1 : Function.Injective J₁)
    (hr1 : LinearMap.range J₁ = LinearMap.range (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩))
    (hm1 : ∀ v x y, majAt (Pi.basisFun K₀ (Fin R.D)) R.XE v x y =
      majAt u (kFrame (fun _ => (Nat.card Y.Ps.H : ℝ)) U) v (J₁ x) (J₁ y))
    (hsand : ∀ z ∈ M, z ∈ LinearMap.range (epOp ρ ⟨Y.Ps.H, Y.Ps.chi⟩) →
      ∃ x ∈ R.RR, J₁ x = (Nat.card Y.Ps.H : 𝓞 K₀) • z) :
    SideMaps D P (q) (lam0 D) := by
  have hQ : 1 ≤ Q := hq.trans hroom
  obtain ⟨lev, hd, hδ⟩ := scale_and_levels D hQ hg
  obtain ⟨χ₀, hχ₀⟩ := liftChar K₀ Y.P0.H Y.P0.chi
  obtain ⟨χ, hχ⟩ := liftChar K₀ Y.Ps.H Y.Ps.chi
  obtain ⟨hm, hnear⟩ := multiplicities Y labs fac lev χ₀ χ hχ₀ hχ
  rw [Integral.epOp_eq_epP ρ Y.P0.H Y.P0.chi χ₀ hχ₀] at hr0
  rw [Integral.epOp_eq_epP ρ Y.Ps.H Y.Ps.chi χ hχ] at hr1 hsand
  have hs0 := from_embedding (Pi.basisFun K₀ (Fin P.D)) P.XE u U hU J
    (Nat.card Y.P0.H) Nat.card_pos hm0
  obtain ⟨I, hi, h1, hs1, hidx1⟩ := identify_target D.div.RR.b D.div.RR.X u U
    D.div.RR.L R.RR R.XE M φ J₁ (epP Y.Ps.H χ ρ) (Nat.card Y.Ps.H) Nat.card_pos
    hU hlat hmetric hj1 hr1 hm1 hsand
  have hla : lam0 D = Real.log (Fintype.card G₀) := by rw [lam0, card_tie]
  have hbudget : 3 * (8 * frg D) * q ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hroom (mul_nonneg (by norm_num) hd)) hδ
  exact SideMaps.of_maps u U M Y.T.tau ρ Y.P0.H χ₀ Y.Ps.H χ J I
    (good_of_set Y.T) hm hgood (nbar D) (8 * frg D) (nbar_pos D) hd hnear hU hun
    hj hi hr0 h1 hs0 hs1 hsub hst hidx1 hla hbudget
end Coordinates

#print axioms good_of_set
#print axioms count_lift
#print axioms reserve_le_of_places
#print axioms scale_and_levels
#print axioms multiplicities
#print axioms target_of_averages
#print axioms side_maps_of_levels
end Cyrilumi.Cotes.Representations
end
"""


if __name__ == "__main__":
    main()

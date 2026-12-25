"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.
Reconstruction locale du passage IndefSide.boundsMu vers la borne de base.
Fournir le répertoire src de la formalisation Alpöge et Claude, ab0b7522.
La génération ne nécessite pas les outils privés utilisés pour le parcours
des imports. Vérifier séparément la compilation et les dépendances.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("src", type=Path, help="répertoire qui contient Formalism")
args = parser.parse_args()


def read(name):
    return args.src.joinpath(*name.split(".")).with_suffix(".lean").read_text(encoding="utf-8")


TARGET = Path("AmontBase.lean")
MODULES = (
    (
        "Formalism.QuotientMetricDivisors.RatHermLcvTwist",
        "a155512b79896ecd3cf6afbe7164700ac8eb1fcd69dcdee74f1d675d141e541b",
        ((4, 14), (255, 255)),
    ),
    (
        "Formalism.MirabolicMackeyTheory.StatementT",
        "0177a9fa0fc82de8ab1c8cbfd3fafcb3e0753be37736bb1bc2c2cf97eb1ac16f",
        ((4, 27), (145, 145)),
    ),
    (
        "Formalism.LocalToGlobal.IndefiniteForms.IndefSide",
        "eff45b2225af32f6bfdd328ab1cfcf5bbb0d64e3137ddd473e0c020c5fb8c460",
        ((7, 68), (72, 110), (182, 198), (234, 285), (289, 323),
         (328, 329), (334, 334), (345, 367), (474, 474)),
    ),
    (
        "Formalism.DivisorInequality.StatementObj",
        "1994e47cf15aa1243e3683725e4b6e5065b0a6f9377bc059b283b0fa66f465d5",
        ((7, 14), (17, 75), (426, 426)),
    ),
    (
        "Formalism.LocalToGlobal.IndefiniteForms.IndefUse",
        "58f4a0497d0b80e08cb6ac8f3fa26dc4f0c92f59fdda93d514649a099cf868a6",
        ((7, 112), (118, 140), (144, 234), (271, 334), (536, 536)),
    ),
)

HEADER = """import CyrilumiPlaces
import Formalism.QuotientMetricDivisors.LatticeGlueUnique
import Formalism.HarderNarasimhan.QuotRealize

/-!
CYRILUMI · 25 décembre 2026 · Borne du dual de la base

Reconstruction locale privée par Cyril Szymanski avec ChatGPT et Codex.
Les cinq extraits proviennent de la formalisation Alpöge et Claude,
leanprover-community/riemann-hypothesis, révision ab0b7522.
Le générateur mkbase.py contrôle chaque module complet par SHA-256.
Les plages indiquées se rapportent aux fichiers originaux de src/.
Les sections supplémentaires isolent les ouvertures de noms de chaque fichier.

Les noms d'origine sont conservés. Ne pas importer simultanément un module
reconstitué et sa version originale dans un même environnement Lean.
La seule preuve nouvelle est Cyrilumi.AmontBase.base_of_side en fin de fichier.

La proposition générale BoundsMu, les lemmes géométriques, les données
locales et les deux estimations du terme principal et de l'erreur restent
des hypothèses. Le passage par IndefSide ne demande pas le paquet IndefCoreR
ni sa condition de pente maximale fun0.
-/"""

BRIDGE = """noncomputable section
namespace Cyrilumi.AmontBase

open Module NumberField IsDedekindDomain
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef

/-- La borne du dual de la base fournit la prémisse base de limit_of_record.
Les trois dernières hypothèses correspondent à FTie, L3main et errB.
La moyenne dans la conclusion est celle du réseau dual de S. -/
theorem base_of_side {D : Formalism.BasicNotions.D7} (L : Formalism.BasicNotions.SizeData₂ D)
    (hM : Formalism.DivisorInequality.BoundsMu) (hS : SpecDet)
    (hR0 : GramDeterminantQuotientMetric) (hG : LatticeGlue) (hRam : RamBasic)
    {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {N : IndefNum Bs}
    (wf : Df.WF) (S : IndefSide Df N) (hU : S.toIndefData.Untwisted N)
    (eb : ∀ t, HeightOneSpectrum (𝓞 D.what₂.LL) → Fin (Df.dQ t) → Fin (Df.dQ t) → D.what₂.LL)
    (heb : ∀ t w, IsLocBasis (Df.abelian₂ t) w (eb t w))
    (Sy : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) (hSy : S.Tw ⊆ Sy)
    (hG0 : ∀ y, y ∉ Sy → vw y (Df.Gm eb (S.μ y) y) = 0)
    (LG E3 : ℝ) (E2 : Bs.J → ℝ)
    (gy : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ)
    (ηy : HeightOneSpectrum (𝓞 D.what₂.LL) → Bs.J → ℝ)
    (hi : ∀ y ∈ Sy, (vw y (Df.Gm eb (S.μ y) y) : ℝ) ≤ (S.D : ℝ) * gy y)
    (hLG : ∑ y ∈ Sy, lw y * gy y ≤ LG)
    (hiv : ∀ y ∈ S.Tw, ∀ j, (jw (Df.HT j (S.μ y)) y (Df.Tl j (S.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * N.J0 (S.μ y) y j) * (S.D : ℝ) + ηy y j)
    (hE2 : ∀ j, ∑ y ∈ S.Tw, lw y * ηy y j / (S.D : ℝ) ≤ E2 j)
    (hE3 : ∑ y ∈ Sy, lw y * (2 / ellw y ^ 2) ≤ E3)
    (e : Bs.J ≃ Fin D.R.m) {w El3 err : ℝ}
    (tie : ∀ y j, N.F0 y j = L.F ((e j).val + 1) (D.plEq.symm y))
    (main : (∑ j, N.l3 j) ≤ w + El3)
    (errors : El3 + LG + (∑ j, (N.E1 j + E2 j)) + E3 ≤ err) :
    S.muCC - meanLog S.κ ≤ w + L.Fo + err := by
  have h := S.boundsMu hM hS hR0 hG hRam wf hU eb heb Sy hSy hG0 LG E3 E2 gy ηy
    hi hLG hiv hE2 hE3
  exact Cyrilumi.Places.base_from_places L e S.Tw N.F0 tie
    (fun y hy j => (hU y hy j).2) N.l3 N.E1 E2
    (μ := S.muCC) (κ := meanLog S.κ) h main errors

#print axioms Formalism.L2.Indef.IndefSide.boundsMu
#print axioms Cyrilumi.AmontBase.base_of_side

end Cyrilumi.AmontBase
end"""


def extract(name, digest, intervals):
    """Les extraits gardent à l'identique les lignes de chaque déclaration."""
    source = read(name)
    if sha256(source.encode("utf-8")).hexdigest() != digest:
        raise ValueError(f"Module source modifié : {name}")
    lines = source.splitlines()
    result = ["section", f"-- {name} · SHA-256 {digest}"]
    previous = 0
    for start, stop in intervals:
        if not (previous < start <= stop <= len(lines)):
            raise ValueError((name, start, stop))
        result.append(f"-- {name} L{start}–{stop}\n" + "\n".join(lines[start - 1:stop]))
        previous = stop
    # Chacun de ces cinq fichiers s'achève dans une section noncomputable
    # restée ouverte. Fermer celle-ci puis la section d'isolation locale.
    result.append("end\nend")
    return "\n\n".join(result)


def main():
    parts = [HEADER, *(extract(*entry) for entry in MODULES), BRIDGE]
    output = "\n\n".join(parts) + "\n"
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|partial|fun0)\b", "\n".join(parts[1:])):
        raise ValueError("Déclaration ou preuve à contrôler.")
    original = "\n".join(read(MODULES[-1][0]).splitlines()[270:334])
    if output.count(original) != 1:
        raise ValueError("L'énoncé et la preuve de IndefSide.boundsMu ont changé.")
    data = output.encode("utf-8")
    if TARGET.exists():
        if TARGET.read_bytes() != data:
            raise FileExistsError("AmontBase.lean existe déjà avec un autre contenu.")
    else:
        with TARGET.open("xb") as stream:
            stream.write(data)
    print(TARGET.name, len(output.splitlines()), "lignes", sha256(data).hexdigest())


if __name__ == "__main__":
    main()

"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.
Reproduction locale de deux majorations d'Alpöge et Claude, ab0b7522.
Passer le répertoire src du projet de référence en argument. Le script lit
sept sources locales et produit AmontGa.lean dans le répertoire courant.
Aucun fichier différent n'est écrasé."""
from hashlib import sha256
from pathlib import Path
import re

import argparse

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("src", type=Path, help="répertoire qui contient Formalism")
args = parser.parse_args()


def read(module):
    path = args.src.joinpath(*module.split(".")).with_suffix(".lean")
    return path.read_text(encoding="utf-8")


growth = "Formalism.SharpRestriction.GrowthBounds."
division = "Formalism.SharpRestriction.Divisibility."
hooks = division + "HookProducts."

parts = ["""import Formalism.SharpRestriction.Divisibility.SlopeExcess.ConstRankBaseLePolyFourth
import Formalism.SharpRestriction.GrowthBounds.LogarithmicSums.NotSingularOfCentral
import Formalism.LocalRingCardinality.DataExtra
import Formalism.LocalRingCardinality.RankBoundMonotoneInDimension

/-!
Reconstruction locale privée pour CYRILUMI.
Extraits de la formalisation Alpöge et Claude, version ab0b7522.
Les numéros de lignes se rapportent aux modules originaux.
Les deux modules finaux sont repris intégralement après leurs imports.
-/"""]


def extract(module, digest, *items):
    text = read(module)
    if sha256(text.encode("utf-8")).hexdigest() != digest:
        raise ValueError(f"Source différente pour {module}")
    lines = text.splitlines()
    pieces = []
    for item in items:
        if isinstance(item, str):
            pieces.append(item)
            continue
        start, stop = item
        if not (1 <= start <= stop <= len(lines)):
            raise ValueError((module, start, stop))
        pieces.append(f"-- {module} L{start}–{stop}\n" + "\n".join(lines[start-1:stop]))
    parts.append("\n\n".join(pieces))


extract(growth + "CornerGLContinuity",
        "4aa5d5bfdb8572b0ca49903bf784d1fe25e91f46a3771983b9c4b2ba972eeacd",
        (13, 19), (108, 109), (339, 341))

# Le module de définitions WeilJacquetShalikaLaw n'est pas nécessaire.
# Seul BasicNotions fournit les deux noms lpF et lpFeasible de ces preuves.
extract(growth + "AdmissibleIntegers.FirstTermSizeBound",
        "80b86e4ba04994f157636f94057051e5f878343a5d421de582a8246a87a34b6b",
        (3, 5), "open Formalism.BasicNotions", (8, 102), (319, 321))

extract(growth + "JointsLit",
        "6dbf7594e736c2bae45a454721e5c64f71c44367fa617917b21d5a3f165b5ae6",
        (10, 11), (523, 567), (574, 574), "end")

extract(growth + "TopChoiceBounds",
        "6408ba89189f27bff7c50042067d1cb8a8af79a3bef2f6e2df2e638ed53bc51e",
        (2994, 3000), (3183, 3183), (3814, 3880), (4091, 4093))

extract(division + "WeightDegreeSizes",
        "7f217e6e208c5054cf1ecd619e93cf782f47de697509aed9814b607acb950458",
        (27, 29), (287, 303), (697, 697), (2690, 2692))

extract(hooks + "CardLiftsEq",
        "59e02274b350af5f1bdc5b4d1685cfdae9eae6a9f64713c8bcdf5f12d514cf7b",
        (8, 288))
extract(hooks + "LwPNonneg",
        "7a50d2b8462aeb420045a9e296d98d61fb9c839bdb030e13c69ed14f623d3c70",
        (8, 265))

parts.append("""#print axioms Formalism.MainNotions.DIV.HookProducts.Row4.ga_pow
#print axioms Formalism.MainNotions.DIV.HookProducts.HookProductWeightBounds.fo_pow""")
result = "\n\n".join(parts) + "\n"
if re.search(r"\b(?:sorry|admit|axiom)\b", result):
    raise ValueError("Déclaration ou preuve à contrôler.")
for name in ("CardLiftsEq", "LwPNonneg"):
    body = "\n".join(read(hooks + name).splitlines()[7:])
    if result.count(body) != 1:
        raise ValueError(f"Corps non identique pour {name}")
target = Path("AmontGa.lean")
if target.exists():
    if target.read_bytes() != result.encode("utf-8"):
        raise FileExistsError("AmontGa.lean existe déjà avec un autre contenu.")
else:
    with target.open("xb") as stream:
        stream.write(result.encode("utf-8"))
print(target.name, len(result.splitlines()), "lignes", sha256(target.read_bytes()).hexdigest())

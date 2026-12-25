"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Reconstitue localement la preuve de lattice_gluing d'Alpöge et Claude,
révision ab0b7522. Donner en argument le dossier src du projet original.
Le fichier AmontGlue.lean est créé dans le répertoire courant. Il importe
AmontBase. Aucun fichier de contenu différent n'est écrasé.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re


MODULE = "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.SecondStepGluing"
SOURCE_SHA256 = "2947b2374052dc09137efd50418848091774ef3b2e5a9993b0da5624e49d8d71"
INTERVALS = ((7, 42), (48, 196), (203, 203), (252, 258), (346, 346))
TARGET = Path("AmontGlue.lean")

HEADER = """import AmontBase

/-!
CYRILUMI · Recollement des réseaux

Reconstruction locale par Cyril Szymanski avec ChatGPT et Codex.
Extraits de la formalisation Alpöge et Claude, révision ab0b7522 de
leanprover-community/riemann-hypothesis. Les plages indiquées se rapportent
au module original dont mkglue.py vérifie l'empreinte complète.
Les noms d'origine sont conservés. Une importation simultanée du module
original et de ces extraits créerait des déclarations en double.
-/"""


def build(source):
    """Conserve les déclarations originales et clôt la section noncomputable."""
    source = source.replace("\r\n", "\n")
    if sha256(source.encode("utf-8")).hexdigest() != SOURCE_SHA256:
        raise ValueError(f"Source différente pour {MODULE}")
    lines = source.splitlines()
    parts = [HEADER, f"-- {MODULE} · SHA-256 {SOURCE_SHA256}"]
    previous = 0
    for first, last in INTERVALS:
        if not (previous < first <= last <= len(lines)):
            raise ValueError((MODULE, first, last))
        parts.append(f"-- {MODULE} L{first}–{last}\n" + "\n".join(lines[first-1:last]))
        previous = last
    parts.extend(("end", "#print axioms Formalism.DivisionValues.lattice_gluing"))
    text = "\n\n".join(parts) + "\n"
    if text.count("\n".join(lines[255:258])) != 1:
        raise ValueError("Énoncé ou preuve de lattice_gluing modifiés.")
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|partial|fun0)\b", text):
        raise ValueError("Déclaration ou preuve à contrôler.")
    return text.encode("utf-8")


def save(data):
    if TARGET.exists():
        if TARGET.read_bytes() != data:
            raise FileExistsError(f"{TARGET} existe déjà avec un autre contenu.")
    else:
        with TARGET.open("xb") as stream:
            stream.write(data)
    print(TARGET.name, len(data.splitlines()), "lignes", sha256(data).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="répertoire qui contient Formalism")
    args = parser.parse_args()
    path = args.src.joinpath(*MODULE.split(".")).with_suffix(".lean")
    save(build(path.read_text(encoding="utf-8")))


if __name__ == "__main__":
    main()

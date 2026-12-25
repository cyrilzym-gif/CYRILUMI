"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Assemble les extraits locaux de leanprover-community/riemann-hypothesis
(Alpöge et Claude, ab0b7522) nécessaires au test sur BlockDat. Utiliser
python -B extraire_blocs.py chemin/vers/riemann-hypothesis/src
puis la même commande avec --check pour comparer. Aucun téléchargement.
"""
import argparse
from hashlib import sha256
from pathlib import Path


TARGET = Path("BlocsLocaux.lean")
EXPECTED = "bc358fd6d7c888bc559bfb92433e2fae52151833e73a6691879735b2f5337407"
# Nom du module, empreinte du texte, lignes inclusives et instructions de portée.
BLOCKS = [
    ("Formalism.QuotientMetricDivisors.ClassSumDualLe",
     "c3197f40c9af6e3c71533d503c003c063fee488db1ac3d577ae3f5a755473be1",
     ["4-41", "end Formalism.DivisionValues"]),
    ("Formalism.QuotientMetricDivisors.ClassSumDualGeF",
     "83724d449fa993c235536d7754348ee78032972d55e3ca532d44b7179a547811",
     ["4-20", "end Formalism.DivisionValues"]),
    ("Formalism.LocalToGlobal.Divisibility.ClassSum",
     "9bdf904892d865c18f4f3df1e0223bedee6cca191a03e82ce1ca00494ce26a2b",
     ["5-110"]),
    ("Formalism.LocalToGlobal.Divisibility.GoodPartHermitianSpec",
     "89f10f2aa200ccd749b878d4bddb9bdb85ef3a0f33f801f0797e024f7ab71e17",
     ["4-279", "299-301"]),
    ("Formalism.QuotientMetricDivisors.HermitianTwistDivisors.AuxStatement14",
     "d67431d9b9ca0f55c5233403e5655b42e074499e733fa125c8b522118a5df3a2",
     ["9-16", "67", "124-141", "open exponent_index_lattice", "507-552"]),
    ("Formalism.LocalToGlobal.Divisibility.ProjLemmas",
     "6cae7fdb0f88090708e9b9e47ab2726fb7637742bdc1a9e5177400fa5dc65101",
     ["6-1086", "1278-1280", "1288-1289", "1306"]),
    ("Formalism.LocalToGlobal.Columns.HeckeSp",
     "b879faffdd19e3fd706a773bfab42adbc81c2ad88695520a6bf78c65dd19b6ca",
     ["6-8", "open Module Module.End", "14", "24-26", "502", "572", "580-583", "end Formalism.L2.Col"]),
    ("Formalism.LocalToGlobal.Divisibility.RowLat",
     "1729d2b3a464930b7dd3211089d1034942417a09400b87df14420c2d5532ed33",
     ["8-15", "44-81", "97-98", "103-105", "109-114", "126-128", "132", "136-140", "151", "166-170", "176-200", "end Formalism.L2.DIV"]),
    ("Formalism.LocalToGlobal.Divisibility.RowLatLemmas",
     "3adabebd18d37ef61551a971fc3135495f8e11d7e498ebeee1da07792c413d01",
     ["11-30", "38-39", "54-56", "end Basic", "end BlockDat", "247-250", "280-289", "end BlockDat", "end Formalism.L2.DIV"]),
    ("Formalism.LocalToGlobal.IndefiniteReal.CxPassSand",
     "84dfe546b28f78b4c3945fdbd714238fe439d1f7c7e7478980726d2b4495fb91",
     ["10-368"]),
]


def digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def render(read):
    lean = "import CyrilumiRaccordClasses\n"
    for module, expected, steps in BLOCKS:
        source = read(module)
        if digest(source) != expected:
            raise ValueError(f"Vérifier la révision du module {module}")
        lines = source.splitlines()
        lean += "\nsection\n-- " + module.split(".")[-1] + "\n"
        for step in steps:
            if step[0].isdigit():
                endpoints = list(map(int, step.split("-")))
                start, stop = endpoints[0], endpoints[-1]
                if not 1 <= start <= stop <= len(lines):
                    raise ValueError(f"Lignes incorrectes dans {module}, {step}")
                lean += "\n".join(lines[start-1:stop]) + "\n"
            else:
                lean += step + "\n"
        lean += "end\nend\n"
    if digest(lean) != EXPECTED:
        raise ValueError("Empreinte finale différente")
    return lean


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    def read(module):
        path = args.src.joinpath(*module.split(".")).with_suffix(".lean")
        return path.read_text(encoding="utf-8")

    lean = render(read)
    if TARGET.exists():
        if TARGET.read_text(encoding="utf-8") != lean:
            raise SystemExit(f"{TARGET} diffère. Aucune modification.")
    elif args.check:
        raise SystemExit(f"{TARGET} absent")
    else:
        with TARGET.open("x", encoding="utf-8", newline="\n") as out:
            out.write(lean)
    print(TARGET, EXPECTED)


if __name__ == "__main__":
    main()

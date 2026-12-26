"""CYRILUMI · 26 décembre 2026.
Préparer les deux dépendances à partir d'une copie autorisée de src,
révision ab0b7522 de leanprover-community/riemann-hypothesis.
Les chemins, empreintes et plages sont ceux du contrôle local.
Ce script ne résout pas les imports antérieurs de CYRILUMI.
"""
from pathlib import Path
import argparse
import hashlib

# Chaque plage est inclusive et commence à 1.
MODULES = [('FaceReference.lean',
  'CyrilumiNiveauxDuPaquet',
  '25d26d64d25129ec00d3059604ff6be12326ef2918e32805da9b42fcd805a2c7',
  [['Formalism.LocalToGlobal.IndefiniteForms.PairingConditionOfInverseMatrixIdentity',
    '5705be69e646b87e1e7c37172262d14e5a5a6e5cb04044c4e2fc0420d33311cb',
    [[5, 14], [74, 108], [203, 272]],
    'end Formalism.L2.Indef'],
   ['Formalism.ThetaSupremumBounds.StatementE',
    'e148fd9b0489e872dc44e26f53408a6ddecb6d4b25b84c6b20933a8515beda82',
    [[8, 10], [18, 21]],
    'end Formalism.DimensionVariation'],
   ['Formalism.ThetaSupremumBounds.DivIneqExplicit6',
    '9fa670c7e7d04cce89ba8931ffc3cea8394ae2407d0061ada391b332f9f0479a',
    [[6, 22]],
    'end Formalism.DimensionVariation'],
   ['Formalism.ThetaSupremumBounds.StatementCB',
    '33071a67366f8981442b6749ed69f593f906b71439e709bd6b75c789512307ab',
    [[5, 15], [148, 167]],
    'end Formalism.DimensionVariation'],
   ['Formalism.LocalToGlobal.Divisibility.Inputs',
    '7b8ca58faa37cee1f345a66c69fc97c400030b9ee0cae3e5ab5d5bf1afde45ad',
    [[8, 374], [381, 385]],
    'end Formalism.L2.DIV'],
   ['Formalism.LocalToGlobal.Divisibility.ConstantGeTwentyEight',
    '4713087be5bc51d5a1a642f74ab5336d438e62a895b111be8f706ddcff42be5b',
    [[5, 103]],
    'end GenericR\nend Formalism.L2.DIV'],
   ['Formalism.LocalToGlobal.Divisibility.RowSideTie',
    '70be3a1abe2c8178eef543bd00d231af7199a0f69658850d75c1e4ec1c946f3f',
    [[7, 25]],
    'end Generic\nend Formalism.L2.DIV'],
   ['Formalism.LocalToGlobal.GroupLattices.ServJointF',
    '93f3587bcf6d2ee6cd6b54b509736fff65f7d1e59bc7a480030acc927d2db2a9',
    [[3, 8], [12, 40]],
    'end Formalism.L2.G.ServJointF'],
   ['Formalism.LocalToGlobal.Divisibility.RecBridge',
    'ba20a46a7a5132ecd646b85dfd4ec4df838e818543083930b34d2a11533e962b',
    [[17, 23], [588, 588], [387, 388], [590, 631]],
    'end Formalism.L2.DIV']]),
 ('PentesReference.lean',
  'FaceReference',
  '934a47d397effae33770fddf0360231e793055706c59bf76efca57834e1f1dac',
  [['Formalism.QuotientMetricDivisors.ScalarLiftLowerBoundFull',
    '6a0b4c5c35e3628d997b16bac11739257e4096b8cab871797e1f063ac7c32188',
    [[12, 17], [52, 87]],
    'end Formalism.DivisionValues'],
   ['Formalism.QuotientMetricDivisors.HermitianTwistDivisors.GlobalBoundRefinements',
    '760e8bc02fe8a370e1f695df0b537ad876be1b610c4cde5c9057df0f211d5d00',
    [[13, 18], [34, 91]],
    'end Formalism.DivisionValues'],
   ['Formalism.QuotientMetricDivisors.SixthReductionExplicit',
    'ea324327228e057bdbb5eaf654d0bffa970f42f2f6f97facd0ec6dbdf4accec7',
    [[4, 4], [5, 7], [9, 9]],
    'end Formalism.DivisionValues'],
   ['Formalism.LocalToGlobal.Divisibility.DivisionHeightBoundStatement',
    'acd6d35e584cda27acd508e09a7cb0c22572041d1ee40c2c3200e822b7ed2804',
    [[19, 111], [131, 180]],
    'end Numbers\nend Formalism.L2.DIV'],
   ['Formalism.SharpRestriction.Divisibility.HookProducts.RBTieFrame',
    '83d04f61bb1700483931c7b56d483ac4468e0e6d69ce94803d64227d0d246ea2',
    [[3, 164]],
    ''],
   ['Formalism.SharpRestriction.Divisibility.HookProducts.RBTieSlope',
    'adbf648febc50a8dcd30b8ee9409ec115407a66a2721cd8bf21f31564fdd5433',
    [[3, 79]],
    ''],
   ['Formalism.SharpRestriction.Divisibility.HookProducts.RBTieOp',
    '4ec1f0774902b6c3ea9f813a422f71cf12ce47f5ce60c6fe5ad55c343f30d430',
    [[4, 166]],
    ''],
   ['Formalism.SharpRestriction.Divisibility.HookProducts.RBTieMu',
    '785f33c7f086d05a9a988ddd68dcceb285007e14a297e2571c144d8ec1bb58d2',
    [[6, 98]],
    ''],
   ['Formalism.SharpRestriction.Divisibility.HookProducts.NormAtEqSqrtMajAt',
    '4b9eb0c59f10e6f2d1572f171acb62139955867e9e7fe3b739f975ecd0e9537b',
    [[5, 125]],
    '']])]

def render(src, parent, slices):
    out = ["import " + parent]
    for name, digest, ranges, closing in slices:
        full = src.joinpath(*name.split(".")).with_suffix(".lean")
        original = full.read_text(encoding="utf-8")
        if hashlib.sha256(original.encode()).hexdigest() != digest:
            raise ValueError(f"Révision ou contenu différent pour {name}")
        lines = original.splitlines()
        out.extend(["section", "-- " + name])
        for a, b in ranges:
            if not 1 <= a <= b <= len(lines):
                raise ValueError(f"Plage incorrecte pour {name}")
            out.append("\n".join(lines[a-1:b]))
        out.extend([closing, "end"])
        if not name.endswith(".SixthReductionExplicit"):
            out.append("end")
    return "\n".join(out) + "\n"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path)
    parser.add_argument("--out", type=Path, default=Path("."))
    args = parser.parse_args()
    outputs = {}
    for filename, parent, expected, slices in MODULES:
        content = render(args.src, parent, slices).encode("utf-8")
        if hashlib.sha256(content).hexdigest() != expected:
            raise ValueError(f"Empreinte finale différente pour {filename}")
        target = args.out / filename
        if target.exists() and target.read_bytes() != content:
            raise FileExistsError(target)
        outputs[target] = content
    args.out.mkdir(exist_ok=True, parents=True)
    for target, content in outputs.items():
        if not target.exists():
            with target.open("xb") as handle:
                handle.write(content)
        print(target, hashlib.sha256(content).hexdigest())

if __name__ == "__main__":
    main()

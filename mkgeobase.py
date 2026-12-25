"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Reconstitue GeoBase.lean à partir de cinq sources locales de la formalisation
Alpöge et Claude, leanprover-community/riemann-hypothesis, révision ab0b7522.
Exemple d'appel : python -B mkgeobase.py /chemin/vers/riemann-hypothesis/src
La sortie importe AmontBase. Aucun fichier différent n'est écrasé.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re


QUOTIENT = "Formalism.QuotientMetricDivisors."
HERMITIAN = QUOTIENT + "HermitianTwistDivisors."
RAM = "Formalism.MirabolicMackeyTheory.MirabolicMackeyProofs.RamBasic"
AUX = "namespace Cyrilumi.GeoAux\nopen Formalism.DivisionValues"
END_AUX = "end Cyrilumi.GeoAux"

# Les chaînes ajoutées ne modifient que la portée des noms.
MODULES = (
    (HERMITIAN + "ConjTransposeEqOfPosDef",
     "401b03045a778b1d8ddc21fb4a217e12061d98fbaa28432c5286271b34e5a2ff",
     ((4, 92),)),
    (HERMITIAN + "SpecDet",
     "4147ddaf98607be74e41e1ebf9b60d7b3215cefa51c5ce7799a9fd272d05e2fb",
     ((4, 179),)),
    (QUOTIENT + "ProdFormula",
     "1e3f9e89160a57718d030ff4a0793e304d773799ffecce17238a200b0b767e6b",
     ((4, 7), AUX, (41, 47), END_AUX)),
    (HERMITIAN + "ValBasic",
     "0cca3da9777ef77c479ebe92ccf5eabe474686daa5210cacaa3330ffff2076e1",
     ((4, 7), AUX, (11, 130), (144, 151), END_AUX)),
    (RAM,
     "586c74d748f57572099aa98b774250117dcc716baa22b07e17acdb573bfef77d",
     ((7, 13), "open Cyrilumi.GeoAux (valuation_basic_properties)",
      (15, 64), (154, 168), (190, 190))),
)

HEADER = """import AmontBase

/-!
CYRILUMI · 25 décembre 2026 · Deux déterminants et une borne de ramification

Assemblage par Cyril Szymanski avec ChatGPT et Codex.
Les preuves sont celles de la formalisation Alpöge et Claude,
leanprover-community/riemann-hypothesis, révision ab0b7522.
Les empreintes SHA-256 portent sur les modules complets en UTF-8 avec fins
de ligne LF. Les numéros de lignes se rapportent aux sources de src/.

Le générateur mkgeobase.py conserve intégralement les deux modules de
déterminants après leurs imports. Il isole la définition de ValBasic et
sa preuve dans Cyrilumi.GeoAux, puis ouvre ce nom dans le fragment RamBasic.
Les trois théorèmes principaux gardent leur nom d'origine. Ne pas importer
simultanément leurs versions originales et cette reconstruction.

La conjonction finale fournit les arguments hS, hR0 et hRam de side_bounds.
Les autres prémisses de cette borne restent à traiter séparément.
-/"""

BRIDGE = """namespace Cyrilumi.GeoBase

/-- Trois prémisses de la borne de base, dans l'ordre de leur utilisation. -/
theorem geometric_inputs :
    Formalism.DivisionValues.SpecDet ∧
    Formalism.DivisionValues.GramDeterminantQuotientMetric ∧
    Formalism.EigenvalueLevelCeiling.RamBasic :=
  ⟨Formalism.DivisionValues.spectral_determinant_formula,
   Formalism.DivisionValues.gram_determinant_quotient_metric,
   Formalism.EigenvalueLevelCeiling.ramified_basic_bound⟩

end Cyrilumi.GeoBase

#print axioms Formalism.DivisionValues.spectral_determinant_formula
#print axioms Formalism.DivisionValues.gram_determinant_quotient_metric
#print axioms Formalism.EigenvalueLevelCeiling.ramified_basic_bound
#print axioms Cyrilumi.GeoBase.geometric_inputs"""


def render(read):
    parts = [HEADER]
    for name, digest, items in MODULES:
        source = read(name)
        if sha256(source.encode("utf-8")).hexdigest() != digest:
            raise ValueError(f"Source différente pour {name}")
        lines = source.splitlines()
        pieces = ["section", f"-- {name} · SHA-256 {digest}"]
        last = 0
        for item in items:
            if isinstance(item, str):
                pieces.append(item)
                continue
            start, stop = item
            if not (last < start <= stop <= len(lines)):
                raise ValueError((name, start, stop))
            body = "\n".join(lines[start - 1:stop])
            pieces.append(f"-- {name} L{start}–{stop}\n{body}")
            last = stop
        # Fermer la section noncomputable d'origine et la section d'isolation.
        pieces.append("end\nend")
        parts.append("\n\n".join(pieces))
    parts.append(BRIDGE)
    output = "\n\n".join(parts) + "\n"
    if re.search(r"\b(?:sorry|admit|axiom|unsafe|partial|fun0)\b", output):
        raise ValueError("Déclaration ou preuve à contrôler.")
    return output


def save(output):
    target = Path("GeoBase.lean")
    data = output.encode("utf-8")
    if target.exists():
        if target.read_bytes() != data:
            raise FileExistsError(f"{target} existe déjà avec un autre contenu.")
    else:
        with target.open("xb") as stream:
            stream.write(data)
    print(target.name, len(output.splitlines()), "lignes", sha256(target.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="répertoire qui contient Formalism")
    args = parser.parse_args()

    def read(module):
        path = args.src.joinpath(*module.split(".")).with_suffix(".lean")
        return path.read_text(encoding="utf-8")

    save(render(read))


if __name__ == "__main__":
    main()

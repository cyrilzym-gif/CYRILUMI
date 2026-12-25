"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Reconstitue les sept tranches de la borne de base à partir de 64 modules
d'Alpöge et Claude, leanprover-community/riemann-hypothesis, révision ab0b7522.
Passer le répertoire src du projet original en argument. Les sept fichiers
TrancheBase1.lean à TrancheBase7.lean sont produits dans le répertoire courant.

Les sources en UTF-8 peuvent employer LF ou CRLF. Les sorties sont en UTF-8
avec LF. Tous les contrôles précèdent la création des fichiers manquants.
Un fichier existant est conservé si ses octets sont identiques, sinon le
programme s'arrête. L'option --check vérifie les sept fichiers sans écrire.

Les imports sont regroupés et chaque corps est isolé dans une section Lean.
Les noms de déclaration sont conservés. Une importation simultanée avec les
modules originaux, AmontBase, AmontGlue ou GeoBase créerait des doublons.
La compilation séparée requiert CyrilumiPlaces et les dépendances indiquées
en tête de la première tranche. Ce programme ne lance pas Lean.
"""

import argparse
from hashlib import sha256
from pathlib import Path
import re


# L'ordre des modules détermine celui des déclarations et des sept fichiers.
SOURCES = {
  "Formalism.QuotientMetricDivisors.ProdFormula": "1e3f9e89160a57718d030ff4a0793e304d773799ffecce17238a200b0b767e6b",
  "Formalism.QuotientMetricDivisors.RatHermLcvTwist": "a155512b79896ecd3cf6afbe7164700ac8eb1fcd69dcdee74f1d675d141e541b",
  "Formalism.QuotientMetricDivisors.DualMu": "3b51ae77f6a5b73393145e666440d91a29dacaf3f5072e151e88ca9078797da5",
  "Formalism.QuotientMetricDivisors.StatementACE": "26c3529ace645a37057e76f81be4ab593d9d6bc1523b8a99baa9ed3b0c0b05dc",
  "Formalism.LogFactorialIndices.StatementSize": "826342bb663a7c8520d302da2c80438073469fcabdcd0a7b56c4f14dda1827b3",
  "Formalism.QuotientMetricDivisors.StatementJ": "30daee44840ffd444398b9aca66b78ad2cefa2f3432dae09349f3eee9492c7ae",
  "Formalism.QuotientMetricDivisors.StatementE": "7c921848f4832eaeae5a884e42ad84a9ce0b57b70a0591b15e9221a7672c2209",
  "Formalism.QuotientMetricDivisors.StatementK": "c4cec6ca82abe9c43abfb73a5f086add2681c810240b1e63b456be1350d68729",
  "Formalism.MirabolicMackeyTheory.StatementT": "0177a9fa0fc82de8ab1c8cbfd3fafcb3e0753be37736bb1bc2c2cf97eb1ac16f",
  "Formalism.DivisorInequality.StatementObj": "1994e47cf15aa1243e3683725e4b6e5065b0a6f9377bc059b283b0fa66f465d5",
  "Formalism.QuotientMetricDivisors.PassageScaleFree": "9219b3a17263316a1ee1ee24dd2a93c6b23b7bab1e0043256caa354b14b4954a",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.DualMu": "aad41d1ddbf434ad7675ddc53f2ffc9f67ac2cf0029ab0cce071181795f0b7f3",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.DivAssembly": "2a839b4d1932e2cc79e0888eb236ee1a9a994d9a9ecdc6d691b280cb1c18fda7",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.AbsorbE": "58cbb9138e6fce624a671f513776b0255bd610a06df0c7d0c87f6134c8564ab3",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.TheoremDivIneq": "700fb263a927ddbff9470dfbada86f54b494bcd4caf0f30dffd3f370aca0c3b5",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.KappaNormalise": "29ac2894a1d9cb7849a371405111f814a6169ca178075b9f5ef75a38b4bbfeb6",
  "Formalism.BranchSandwichDivisors.StatementR": "7a504bb62851f0f1bb529f7792d6dfb6b8cae55a7980c3b8f9b1fd85610a5c6d",
  "Formalism.BranchSandwichDivisors.BranchIsometryProofs.TransferMean": "18b711c912192cae4915d2e1b7590332a414d6fe349cefb8d50219faae961066",
  "Formalism.BranchSandwichDivisors.BranchIsometryProofs.StepDiii": "7b62709e150613e63a124e906c1b7cd3b749c5e4ddb5d9c31ed5aa045a583105",
  "Formalism.ThetaSupremumBounds.StatementC": "d76e8bdbaa62b8381022075462f4eaf1a560c3ade113cb29f5111e70c0bb4cab",
  "Formalism.ThetaSupremumBounds.GaussianShiftBounds.Assembly": "8f4160cbf5a9217ab8985aa9c372c1e6187c0b5ced155e434983f19f5d115db7",
  "Formalism.QuotientMetricDivisors.DivIntoDual": "f05f1fda9931cb94d47c948eeaa7999bb75ebfa4d70a91d2ac49b6701fbbf420",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ConjTransposeEqOfPosDef": "401b03045a778b1d8ddc21fb4a217e12061d98fbaa28432c5286271b34e5a2ff",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.SpecDet": "4147ddaf98607be74e41e1ebf9b60d7b3215cefa51c5ce7799a9fd272d05e2fb",
  "Formalism.LogFactorialIndices.StatementNorm": "d0b0c847de37f3f9e88949bf055a8e76342b3d8cae385d771d111055c577bed6",
  "Formalism.LogFactorialIndices.SignedSubspaceIndex.LogProductFormula": "92c6d4e2c228f903c9854c434e66b3ab247be7a3ed12d173b7e90ab818aa5e76",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ProdFormula": "0c66b43a55bfeca5f98676ea22b6b98eb9d8d3b8396071f1c83dfe67c917bbf0",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.DeterminantCauchySchwarz": "a39f5d432c8add4a6bd0d6474a569ef1634767ae71b7070eb1446e43d24d4f53",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.LcvBasis": "1175e8664cd71c5a458292a0d6270878acdfa2ed83e27ed83d9b783031f14b9c",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.IdxChange": "3f298c42906c4d96a865eb7d8a3e21409348170ce9c3c0ed454b7dc15463bd6a",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ValBasic": "0cca3da9777ef77c479ebe92ccf5eabe474686daa5210cacaa3330ffff2076e1",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ReductionLemmaSecond": "95944e02177db7cb063f45af737c84bb99231bad8af70631b4d90286870a1712",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ImageLcv": "bda5ba360daa4485cd048bd9c20f6916919125bf7ca3a9a22c1c8a9ad22884ea",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.RatHerm": "5dbd917591b187d79c21b236616ccb2da2c578b477277c371242ab776385eb17",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.LocBasis": "5902c62099999bdc75f1a5ea958f70f51fbeda23c1d516da4cd4ccfa96097307",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ReductionSecondStep": "9115eb10a3b55ca579b6e15d572072bc21e4de142d6efe0763250df5589e037e",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.VwEqZeroOfNotMem": "fdfa655c122a2f2ac9a4b2ed8219a408a3d06adf06c89c1b6457510cdbb7dc8d",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ReductionThirdStepMean": "996e91856323895ed1effa0700c8e1a8f4501017f491e77667d2a10cb28f150b",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.BoundsSum": "7c74c766bd65f0c4500abab6951e59783b422d19fa2657d7d1866e3766be3adb",
  "Formalism.LogFactorialIndices.SignedSubspaceIndex.SumInterlacedBoundFails": "e3fa7cc9d07c683a7d56c0d9c4c6c07fdd5f25ee2f217893d3406be5614db4a4",
  "Formalism.QuotientMetricDivisors.ReductionLemmaZero": "7c464747fd1ecceec5a763b53e300ca51e44f26e5f2e38987f8ce5172e7d035f",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.DivIntoDual": "974e451573dc22658a5af0c7dc0963202b05d05b2b328beaf30daa81c1ec408b",
  "Formalism.QuotientMetricDivisors.BoundsChain": "b468bcc492a24b90302e0f8e7b11b9c75dfb3d832fbfd7f8ee4f4cebbd849006",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.BoundsChain": "bfb3a28d277a2e1c3c55fe43fb84303a482ddae85118ca64576332413890274b",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.JwConj": "257c5031b09662825fe763070e54e3eab0fe1054591975fa9ea3028b78a703b8",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ConjugateWeightLatticeOfGeneral": "5923fb2bd94b965314871a25f53fef59f17d4b75a0a61094d558ee86b9e2b4a5",
  "Formalism.QuotientMetricDivisors.UntwistedChoice": "c88c1a10d3fcd2a6a319d029a8d534816f5f907f93ab13cee0b0d732c018fa4e",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.PlaceSumSquares": "fd0bb96e1e28514844a3e42b6d5f4f5904c66e491d7b9761889c157a9f8d4335",
  "Formalism.MeanHeightDescent.MuMaxMinkowski": "f3ad39d3bf8ea1b1e77466990d0dd8fae33be206ae382b086469458a9461f430",
  "Formalism.MeanHeightDescent.BadRowsNumeric": "d397fd139cc59efa613352921debd183112e72c5bbac9ad651471e158a11c993",
  "Formalism.MeanHeightDescent.StatementA": "fa5182b897c4a9db366e6ab8e1ef149047f8d2c3bd45416425bbd247a6127647",
  "Formalism.MeanHeightDescent.AverageDegreeBounds.CovolumeIntoDivisionHolds": "29c4a5a6b0e724a4369419ddbad4dd018cb6a7b9a9524515794fb35306b3c7a4",
  "Formalism.MeanHeightDescent.AverageDegreeBounds.Assembly": "fee216880a065e11539e5116860415a3d863852132ca984c2c792a7e7b6d702d",
  "Formalism.MeanHeightDescent.AverageDegreeBounds.CovolumeAssemblyHolds": "1546bb392d9165c2ea654bca9877e1ab1486e787fcb5cdddc4bc49d94ff3c339",
  "Formalism.MirabolicMackeyTheory.MirabolicMackeyProofs.RamBasic": "586c74d748f57572099aa98b774250117dcc716baa22b07e17acdb573bfef77d",
  "Formalism.MirabolicMackeyTheory.MirabolicMackeyProofs.LocalConditionsGlobalForm": "21d6d2dff5b73e8a6803339cd1e2c9245da2d7b4bf65ea35efcc723faf8307b0",
  "Formalism.DivisorInequality.DivisorInequalityProofs.BaseLevelBoundsWithCovolumeHolds": "b58c66252db22bf699823a715a9e81fad1f495d5a4bbae9d6f7da083278fb8ec",
  "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.SecondStepGluing": "2947b2374052dc09137efd50418848091774ef3b2e5a9993b0da5624e49d8d71",
  "Formalism.QuotientMetricDivisors.HeightBoundExactNorms": "f58b8c4bdf3903a544703ea3a7d0ed3c11f3c5db4daedaa069de0f7f84e96c2e",
  "Formalism.LocalToGlobal.IndefiniteForms.IndefSide": "eff45b2225af32f6bfdd328ab1cfcf5bbb0d64e3137ddd473e0c020c5fb8c460",
  "Formalism.JacquetSubsetSums.JacquetSubsetSum": "cf90c93c8c328899e02cf2b182465446b67ec75449e71a9048b6f4d4abacab8b",
  "Formalism.JacquetSubsetSums.SeparationTR": "5fec22a599b219efccde3c3eb4c79e467bf5b0460d9399b8aab263c096bd2549",
  "Formalism.QuotientMetricDivisors.DivIntoDualShift": "66362503e4f469dceb57ada72890da2f0e93873c73d38ce3426f249d3888beef",
  "Formalism.LocalToGlobal.IndefiniteForms.IndefUse": "58f4a0497d0b80e08cb6ac8f3fa26dc4f0c92f59fdda93d514649a099cf868a6"
}

# SelectionLemmas est une dépendance de ReductionLemmaFirst. Le théorème
# reduction_first_step figure déjà dans VwEqZeroOfNotMem. TheoremFSharp
# appartient à la fermeture transitive des imports conservés.
OMITTED = {
    "Development.AutomorphicArithmetic.IntegralCasts.CapelliIdentities.SelectionLemmas",
    "Formalism.QuotientMetricDivisors.HermitianTwistDivisors.ReductionLemmaFirst",
    "Formalism.HarderNarasimhan.HarderNarasimhanProofs.TheoremFSharp",
}
RESULTS = (
    "Formalism.DivisorInequality.slope_bounds",
    "Formalism.DivisionValues.gram_determinant_quotient_metric",
    "Formalism.DivisionValues.spectral_determinant_formula",
    "Formalism.DivisionValues.lattice_gluing",
    "Formalism.EigenvalueLevelCeiling.ramified_basic_bound",
    "Formalism.L2.Indef.IndefSide.boundsMu",
)
OUTPUT_SHA256 = (
    "9c6464e697f926d7be769af6bea2773a01ec8ec068ef39e81bc6985f8c999e19",
    "bba40e8fa8326f56b95ef38e82123ad23ba352d7da00bd804099bbe635a1358e",
    "7c48330d86c3bf68343c7dae9ed3f6dc9ce7b4cda387194a4528c7e29fb9d2bc",
    "0dbc3bc10f492867b2a8bae8474ef74b70b53727c0bfb0c142c84eaaf2c7ff9a",
    "72b867abb3e2e9c797710751d5aa6eb565946c2dff670a37f326b531c8b2bc70",
    "5ab0c6f7f1784f9dc55c20f1d33d446e44ce49a57dd935f22fccac504b07da8e",
    "c0ad028aa99bb495c87a0bcfb1962ff34d645644442a481f3697f5e6160d5801",
)
MAX_CHARS = 97_000


def read_module(src, name, digest):
    path = src.joinpath(*name.split(".")).with_suffix(".lean")
    data = path.read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Empreinte SHA-256 inattendue pour {path}")
    text = data.decode("utf-8")
    if re.search(r"\b(?:axiom|admit|sorry|unsafe|run_cmd)\b|#eval\b", text):
        raise ValueError(f"Déclaration ou preuve à contrôler dans {name}")
    return text


def isolate(name, text):
    lines = text.splitlines()
    body = "\n".join(line for line in lines if not line.startswith("import ")).strip()
    scopes = (line.strip() for line in lines if re.match(
        r"^\s*(?:(?:noncomputable )?section\b|namespace |end\b)", line
    ))
    depth = sum(-1 if line.startswith("end") else 1 for line in scopes)
    if depth not in (0, 1):
        raise ValueError(f"Sections inattendues dans {name}")
    return f"section\n-- {name}\n{body}\n" + "end\n" * (depth + 1)


def build(src):
    if len(SOURCES) != 64 or len({name.casefold() for name in SOURCES}) != 64:
        raise ValueError("Le manifeste doit désigner 64 modules distincts.")
    external = {"CyrilumiPlaces"}
    seen = set()
    groups = [[]]
    size = 0
    for name, digest in SOURCES.items():
        text = read_module(src, name, digest)
        for dep in re.findall(r"^import +([\w.'₁₂₃]+)", text, re.MULTILINE):
            if dep in SOURCES:
                if dep not in seen:
                    raise ValueError(f"{name} précède sa dépendance {dep}")
            elif dep not in OMITTED:
                external.add(dep)
        chunk = isolate(name, text)
        if size and size + len(chunk) > MAX_CHARS:
            groups.append([])
            size = 0
        groups[-1].append(chunk)
        size += len(chunk)
        seen.add(name)

    if len(groups) != len(OUTPUT_SHA256):
        raise ValueError("Le découpage ne donne pas les sept tranches attendues.")
    files = {}
    for i, group in enumerate(groups, 1):
        if i == 1:
            header = "\n".join("import " + dep for dep in sorted(external))
        else:
            header = f"import TrancheBase{i-1}"
        text = header + "\n\n" + "\n".join(group)
        if i == len(groups):
            text += "\n" + "\n".join("#print axioms " + n for n in RESULTS) + "\n"
        data = text.encode("utf-8")
        name = f"TrancheBase{i}.lean"
        if sha256(data).hexdigest() != OUTPUT_SHA256[i-1]:
            raise ValueError(f"Empreinte de sortie inattendue pour {name}")
        files[name] = data
    return files


def verify_or_create(files, check):
    names = {name.casefold(): name for name in files}
    existing = set()
    for path in Path.cwd().iterdir():
        name = names.get(path.name.casefold())
        if name is None:
            continue
        if path.name != name or path.is_symlink() or not path.is_file():
            raise FileExistsError(f"Conflit de nom ou de type pour {path}")
        if path.read_bytes() != files[name]:
            raise FileExistsError(f"{path} existe avec un autre contenu.")
        existing.add(name)

    missing = [name for name in files if name not in existing]
    if check and missing:
        raise FileNotFoundError("Fichiers absents — " + ", ".join(missing))
    for name in missing:
        with Path(name).open("xb") as stream:
            stream.write(files[name])
    for name, data in files.items():
        if Path(name).read_bytes() != data:
            raise OSError(f"Échec du contrôle final de {name}")
        print(name, len(data.splitlines()), "lignes", sha256(data).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("src", type=Path, help="répertoire qui contient Formalism")
    parser.add_argument("--check", action="store_true", help="vérifier sans écrire")
    args = parser.parse_args()
    try:
        verify_or_create(build(args.src), args.check)
    except (OSError, ValueError) as error:
        parser.exit(1, f"Erreur — {error}\n")


if __name__ == "__main__":
    main()

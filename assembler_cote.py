"""CYRILUMI · Cyril Szymanski avec ChatGPT et Codex.

Recompiler les preuves du passage avec IndefSide et IndefUse au complet.
Les deux modules locaux doivent être ceux du dépôt CYRILUMI (5d8a11e1).
Lancer dans le répertoire des sources, après extraire_tranches.py.
"""
from pathlib import Path
from hashlib import sha256
import re

sources = (
    ("CyrilumiBaseEffective.lean", "3f92f40ffb991b1eb0e6de9cb389ef8f781d8b4e18183acbc2735d6fea7e64f0"),
    ("CyrilumiPassageBase.lean", "1a612aa87e6f6de80c3617b1a5565a6f27b115b327c2884694b024d948981fcd"),
)

parts = ["""import CyrilumiCinq
import CyrilumiGrilleMarge
import CyrilumiMarge
import CyrilumiRangPositif"""]
for file, digest in sources:
    text = Path(file).read_text(encoding="utf-8")
    if sha256(text.encode("utf-8")).hexdigest() != digest:
        raise ValueError(f"Source différente pour {file}")
    body = re.sub(r"^import [\w.]+\n", "", text, flags=re.MULTILINE).strip()
    parts.append(f"section\n-- {file}\n{body}\nend")
output = ("\n\n".join(parts) + "\n").encode("utf-8")
path = Path("CoteComplet.lean")
if path.exists():
    if path.read_bytes() != output:
        raise FileExistsError(path)
else:
    with path.open("xb") as f:
        f.write(output)
print(path.name, sha256(output).hexdigest())

"""CYRILUMI: exact finite illustrations, not a proof of the general theorem.
SPDX-License-Identifier: MIT
Run with Python 3.11 or later. No third-party Python packages are needed.
"""
from fractions import Fraction as Q
from pathlib import Path
import hashlib
import itertools
import json
import re
import sys
import tomllib

ROOT = Path(__file__).resolve().parent

def require(condition, label):
    if not condition:
        raise RuntimeError(label)

def loss(p, radius):
    return p * radius / (p + radius) if p + radius else Q(0)

def verify_repository():
    configuration = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    require(configuration["require"][0]["rev"] == "0df444a360eaa60ab8c11dca51a86af692955474", "Mathlib revision changed")
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Lean toolchain changed")
    local_imports = 0
    sources = sorted(ROOT.glob("*.lean"))
    for source in sources:
        text = source.read_text(encoding="utf-8")
        require(not re.search(r"\b(?:sorry|admit|sorryAx)\b", text), "Incomplete proof marker: " + source.name)
        require(not re.search(r"^\s*(?:axiom|unsafe)\b", text, re.M), "Unexpected declaration: " + source.name)
        for imported in re.findall(r"^import\s+(\S+)", text, re.M):
            require(not imported.startswith("Formalism"), "Historical upstream import")
            if imported == "Mathlib" or imported.startswith("Mathlib."):
                continue
            require((ROOT / (imported.replace(".", "/") + ".lean")).is_file(), "Missing local import: " + imported)
            local_imports += 1
        require(not re.search(r"(?<![A-Za-z])[A-Za-z]:[\\/]", text), "Absolute Windows path in source")
    manifest = ROOT / "SHA256SUMS.txt"
    require(manifest.is_file(), "Missing public manifest")
    hashes = 0
    seen = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        expected, relative = line.split(maxsplit=1)
        path = (ROOT / relative.lstrip("*")).resolve()
        require(path.is_relative_to(ROOT), "Manifest path escapes repository")
        require(path not in seen, "Duplicate manifest entry")
        seen.add(path)
        require(hashlib.sha256(path.read_bytes()).hexdigest() == expected, "Public file changed: " + relative)
        hashes += 1
    return {"lean_files_scanned": len(sources), "local_imports_resolved": local_imports, "file_hashes_checked": hashes}

def finite_illustrations():
    pointwise = weighted = sharpness = centering = 0
    for p, radius in itertools.product((Q(n, 3) for n in range(7)), (Q(n, 4) for n in range(7))):
        for step in range(31):
            deficit = -p + Q(step, 5)
            lhs = min(max(deficit, Q(0)), radius)
            rhs = radius * (deficit + p) / (radius + p) if radius + p else Q(0)
            require(lhs <= rhs, "Pointwise envelope failed")
            pointwise += 1
        if p + radius:
            weights = (p / (p + radius), radius / (p + radius))
            values = (-radius, p)
            require(sum(w * a for w, a in zip(weights, values)) == 0, "Endpoint mean")
            lhs = sum(w * min(max(-a, Q(0)), radius) for w, a in zip(weights, values))
            require(lhs == loss(p, radius), "Endpoint sharpness")
            sharpness += 1
    values = (Q(-2), Q(-1, 2), Q(1, 3), Q(2))
    for numerator, a, b, drop, slack, radius in itertools.product(range(6), values, values, (Q(0), Q(1, 3), Q(1)), (Q(0), Q(1, 2)), (Q(0), Q(1, 4), Q(1), Q(3))):
        weights = (Q(numerator, 5), 1 - Q(numerator, 5))
        mean = weights[0] * a + weights[1] * b
        floor = mean - drop
        p = max(a - floor, b - floor, Q(0)) + slack
        require(floor <= mean and max(a, b) <= floor + p, "Invalid weighted test input")
        lhs = sum(w * min(max(floor - value, Q(0)), radius) for w, value in zip(weights, (a, b)))
        require(lhs <= loss(p, radius), "Weighted envelope failed")
        weighted += 1
    for q, mean, margin, spread in itertools.product((Q(-1), Q(0), Q(2)), values, (Q(0), Q(1, 3)), (Q(0), Q(2, 3))):
        height = mean - q - margin
        new_height = mean - q
        top = mean + spread
        require(height <= new_height and mean - new_height == q, "Centering identity")
        require(top - new_height == q + spread, "Internal spread identity")
        centering += 1
    return {"pointwise_cases": pointwise, "weighted_cases": weighted, "sharp_endpoint_cases": sharpness, "centering_identity_cases": centering}

def audit_axiom_output(path):
    text = Path(path).read_text(encoding="utf-8")
    require("sorryAx" not in text, "Incomplete proof axiom")
    matches = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text, re.S)
    matches += [""] * len(re.findall(r"does not depend on any axioms", text))
    require(len(matches) >= 12, "Missing axiom reports")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for report in matches:
        actual = {token.strip().strip("'") for token in report.split(",") if token.strip()}
        require(actual <= allowed, "Unexpected axiom: " + repr(actual - allowed))
    return {"axiom_reports_checked": len(matches)}

def main():
    report = {"scope": "finite rational illustrations and file checks; not a Lean compilation"}
    report.update(verify_repository())
    report.update(finite_illustrations())
    if len(sys.argv) == 3 and sys.argv[1] == "--axioms":
        report.update(audit_axiom_output(sys.argv[2]))
    elif len(sys.argv) != 1:
        raise SystemExit("Usage: python verify_rationals.py [--axioms axioms.txt]")
    print(json.dumps(report, ensure_ascii=True, indent=2))

if __name__ == "__main__":
    main()

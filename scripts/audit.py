"""Check handwritten exports against the Lean axiom report, along with style."""

import re, sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")
names = []
for p in [Path("CazenaveBatchDisproofs.lean")]:
    ns = "Cazenave"
    for i, line in enumerate(p.read_text().splitlines(), 1):
        assert len(line) <= 100, (p, i)
        assert not re.search(
            r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", line
        ), (p, i)
        match = re.match(
            r"^(?:noncomputable )?(?:def|theorem|lemma|instance|abbrev) (\w+)", line
        )
        if match:
            names.append(ns + "." + match[1])
audit = "import CazenaveBatchDisproofs\n\n" + "".join(
    "#print axioms " + n + "\n" for n in names
)
if "--generate" in sys.argv:
    Path("verify_axioms.lean").write_text(audit)
    sys.exit(0)
assert Path("verify_axioms.lean").read_text() == audit
log = Path("receipts/lean_axioms.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for n in names:
    m = re.search(
        "'"
        + re.escape(n)
        + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",
        log,
    )
    assert m, n
    if m[1]:
        assert {v.strip() for v in m[1].split(",")} <= allowed, n
build = Path("receipts/lean_build.log").read_text()
assert "Build completed successfully" in build
assert not re.search(r"(?i)warning:|error:|sorryAx|ofReduceBool", build + log)
print("PASS", len(names), "exports and Lean sources")

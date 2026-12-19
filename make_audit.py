"""Generate and validate a complete declaration audit using Lean's own output."""
from pathlib import Path
import re
import sys

def declarations():
    for path in sorted(Path("Prophet").glob("*.lean")):
        nested = False
        for line in path.read_text().splitlines():
            if line == "namespace Buyer":
                nested = True
            if line == "end Buyer":
                nested = False
            match = re.match(r"^theorem (\w+)", line)
            if match:
                yield "Posted." + ("Buyer." if nested else "") + match[1], path

def check(names):
    out = Path("axioms.txt").read_text().splitlines()
    expected = [f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in names]
    if out != expected:
        raise ValueError("Unexpected axiom dependencies or incomplete audit")
    sigs = re.split(r"\n(?=Posted\.)", Path("hypotheses.txt").read_text().strip())
    if len(sigs) != len(names):
        raise ValueError("Incomplete signature list")
    rows = ["# Granular assumption record", "",
            "Each row gives the full Lean type, including implicit parameters, premises and conclusion. "
            "The source links define the bundled economic predicates. The paper explains their meaning.",
            "", "| Declaration and source | Lean signature |", "|---|---|"]
    for (name,path),sig in zip(names.items(),sigs):
        if not sig.startswith(name+" "):
            raise ValueError(name)
        typ = " ".join(sig[len(name):].split()).replace("|",r"\|")
        rows.append(f"| [{name}]({path}) | `{typ}` |")
    Path("ASSUMPTIONS.md").write_text("\n".join(rows)+"\n")
    print(f"PASS {len(names)} signatures, standard kernel dependencies only")

if __name__ == "__main__":
    names = dict(declarations())
    if "--check" in sys.argv:
        check(names)
    else:
        for file, cmd in [("Audit", "#print axioms"), ("Hypotheses", "#check")]:
            Path(file+".lean").write_text("import Prophet\n\n" + "".join(f"{cmd} {n}\n" for n in names))
        print(f"{len(names)} declarations")

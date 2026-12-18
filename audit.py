"""Check every named proof in namespace AB. Reject untracked declaration forms."""
from pathlib import Path
import re
import subprocess
import sys

FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|axioms|native_decide|unsafe|implemented_by|partial|opaque|"
    r"extern|set_option|sorryAx)\b"
)
KEYWORDS = re.compile(r"\b(theorem|lemma|example|instance)\b")
NAMED = re.compile(r"^[ \t]*(theorem|lemma)[ \t]+(\w+)(?=\s|:|\()", re.M)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inventory(file):
    # Conservative source scan, including comments. Keep unsupported syntax visible.
    code = file.read_text()
    named = {m.start(1): m[2] for m in NAMED.finditer(code)}
    for pattern, reason in [(FORBIDDEN, "forbidden token"), (KEYWORDS, "unsupported declaration")]:
        for match in pattern.finditer(code):
            if match.start() not in named:
                line = code.count("\n", 0, match.start()) + 1
                sys.exit(f"{file}:{line}: {reason} {match[0]}")
    return ["AB." + name for name in named.values()]


def main():
    files = [Path("AutomationBottlenecks.lean"), *sorted(Path("AutomationBottlenecks").rglob("*.lean"))]
    names = [name for file in files for name in inventory(file)]
    if not names or len(names) != len(set(names)):
        sys.exit("Empty or duplicate proof inventory")
    source = "import AutomationBottlenecks\n" + "".join(f"#print axioms {n}\n" for n in names)
    run = subprocess.run(["nice", "-n", "15", "lake", "env", "lean", "--stdin"],
                         input=source, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    lines = run.stdout.splitlines()
    if run.returncode or len(lines) != len(names):
        sys.exit("Incomplete Lean audit\n" + run.stdout)
    for name, line in zip(names, lines):
        prefix = f"'{name}' depends on axioms: ["
        if line == f"'{name}' does not depend on any axioms":
            continue
        if not (line.startswith(prefix) and line.endswith("]")
                and set(line[len(prefix):-1].split(", ")) <= ALLOWED):
            sys.exit(f"Unexpected dependency report for {name}: {line}")
    Path("lean_check.log").write_text(run.stdout)
    print(len(names), "proofs passed")


if __name__ == "__main__":
    main()

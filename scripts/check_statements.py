#!/usr/bin/env python3
"""Check every folder that has a Statements.lean against its README tables.

For each folder this checks that
  * every `[`symbol`](file.lean#Lxx)` link in README.md and README.zh-CN.md points to the exact
    defining line in `file.lean`,
  * both READMEs list the exact same ordered `(claim, proof)` pairs and line links,
  * the listed claims match every parameterless `Prop` definition in `Statements.lean`,
  * Lean accepts each proof as a proof of its claim, using only the standard axioms.
Run `lake build` first.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PAIR_LINK = re.compile(
    r"\[`(\w+)`\]\(([^)#]+)#L(\d+)\)\s*/\s*\[`(\w+)`\]\(([^)#]+)#L(\d+)\)"
)
ANY_CODE_LINK = re.compile(r"\[`(\w+)`\]\(([^)#]+)#L(\d+)\)")

LIST_CLAIMS = """
open Lean in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `{module}.Statements | throwError "module not found"
  for n in env.header.moduleData[i.toNat]!.constNames do
    if let some (.defnInfo d) := env.find? n then
      if d.type.isProp then
        logInfo m!"CLAIM {{n}}"
"""


def read_table(folder: Path, filename: str, errors: list[str]) -> list[tuple[str, str]]:
    path = folder / filename
    text = path.read_text()
    pairs: list[tuple[str, str]] = []
    for m in PAIR_LINK.finditer(text):
        claim, c_file, c_line, proof, p_file, p_line = m.groups()
        pairs.append((claim, proof))
    for sym, rel_file, line_str in ANY_CODE_LINK.findall(text):
        target = (folder / rel_file).resolve()
        if not target.is_file():
            errors.append(f"{path.relative_to(ROOT)}: missing link target {rel_file}")
            continue
        lines = target.read_text().splitlines()
        line_no = int(line_str)
        if not (1 <= line_no <= len(lines)):
            errors.append(f"{path.relative_to(ROOT)}: {rel_file}#L{line_no} out of range")
            continue
        line_text = lines[line_no - 1]
        if not re.match(rf"^(?:def|theorem|lemma|structure|abbrev)\s+{re.escape(sym)}\b", line_text):
            errors.append(
                f"{path.relative_to(ROOT)}: {rel_file}#L{line_no} does not define `{sym}` "
                f"(found: {line_text.strip()!r})"
            )
    if not pairs:
        errors.append(f"{path.relative_to(ROOT)}: no claim / proof link pairs found")
    return pairs


def check(folder: Path) -> list[str]:
    errors: list[str] = []
    name, module = folder.name, ".".join(folder.relative_to(ROOT).parts)
    english = read_table(folder, "README.md", errors)
    chinese = read_table(folder, "README.zh-CN.md", errors)
    if english != chinese:
        errors.append(f"{name}: README.md and README.zh-CN.md differ: {english} vs {chinese}")

    source = f"import {module}.Main\n" + LIST_CLAIMS.format(module=module)
    for claim, proof in english:
        source += f"example : {name}.{claim} := {name}.{proof}\n#print axioms {name}.{proof}\n"
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                         capture_output=True, cwd=ROOT)
    if run.returncode:
        errors.append(f"{name}: {run.stdout}{run.stderr}")

    claims: list[str] = []
    for full in re.findall(r"CLAIM (\S+)", run.stdout):
        claim = full.removeprefix(f"{name}.")
        if claim == full:
            errors.append(f"{full}: a claim must be in the namespace {name}")
        else:
            claims.append(claim)
    if not claims:
        errors.append(f"{name}: Lean listed no claims")
    listed = [claim for claim, _ in english]
    if set(claims) != set(listed) or len(claims) != len(listed):
        errors.append(f"{name}: Statements.lean has {claims}, READMEs have {listed}")

    reports = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", run.stdout))
    clean = set(re.findall(r"'([\w.]+)' does not depend on any axioms", run.stdout))
    for _, proof in english:
        full = f"{name}.{proof}"
        if full in clean:
            continue
        if full not in reports:
            errors.append(f"{full}: no axiom report")
            continue
        extra = set(re.split(r",\s*", reports[full])) - ALLOWED
        if extra:
            errors.append(f"{full} uses {', '.join(sorted(extra))}")
    if not errors:
        print(f"{name}: {len(claims)} claims, line links, proofs, and standard axioms verified")
    return errors


FILES = ("Statements.lean", "Main.lean", "README.md", "README.zh-CN.md")
folders = sorted(p for p in (ROOT / "ClassicsLean4").iterdir() if p.is_dir())
problems = [] if folders else ["no folders found"]
for folder in folders:
    missing = [f"{folder.name}: {f} is missing" for f in FILES if not (folder / f).is_file()]
    problems += missing or check(folder)
if problems:
    print("\n".join(problems), file=sys.stderr)
sys.exit(bool(problems))

#!/usr/bin/env python3
"""Check every folder that has a Statements.lean against its README tables.

Lean itself lists the claims: every definition in Statements.lean that has type `Prop` or a docstring
starting with a row number. A claim must have both, as in `K4.`, and must be in the namespace named
after the folder. For each folder this checks that
  * rows K1, K2, ... of README.md and README.zh-CN.md each name the claim with that number,
  * both READMEs give the same proof for it,
  * Lean accepts each proof as a proof of its claim, using only the standard axioms.
Run `lake build` first.
"""

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROW = re.compile(r"^\| *(K\d+) *\|(.*)$", re.M)
PAIR = re.compile(r"`(\w+)` / `(\w+)`")

LIST_CLAIMS = """
open Lean in
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `{module}.Statements | throwError "module not found"
  for n in env.header.moduleData[i.toNat]!.constNames do
    if let some (.defnInfo d) := env.find? n then
      let label := (((← findDocString? env n).getD "").trimAscii.toString.splitOn ".").head!
      let numbered := label.startsWith "K" && label.length > 1 && (label.drop 1).all Char.isDigit
      if d.type.isProp || numbered then
        logInfo m!"CLAIM {{n}} {{if numbered then label else "-"}} {{d.type.isProp}}"
"""


def read_table(path: Path, errors: list[str]) -> dict[str, tuple[str, str]]:
    table = {}
    for number, row in ROW.findall(path.read_text()):
        pairs = PAIR.findall(row)
        if len(pairs) != 1 or number in table:
            errors.append(f"{path.relative_to(ROOT)}: {number} must be one row with one claim / proof")
        else:
            table[number] = pairs[0]
    return table


def check(folder: Path) -> list[str]:
    errors: list[str] = []
    name, module = folder.name, ".".join(folder.relative_to(ROOT).parts)
    english, chinese = (read_table(folder / f, errors) for f in ("README.md", "README.zh-CN.md"))
    for number in sorted(english.keys() | chinese.keys()):
        if english.get(number) != chinese.get(number):
            errors.append(f"{name} {number}: the READMEs differ: "
                          f"{english.get(number)} and {chinese.get(number)}")

    source = f"import {module}.Main\n" + LIST_CLAIMS.format(module=module)
    for claim, proof in english.values():
        source += f"example : {name}.{claim} := {name}.{proof}\n#print axioms {name}.{proof}\n"
    run = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                         capture_output=True, cwd=ROOT)
    if run.returncode:
        errors.append(f"{name}: {run.stdout}{run.stderr}")

    claims: dict[str, str] = {}
    for full, number, is_prop in re.findall(r"CLAIM (\S+) (\S+) (\w+)", run.stdout):
        claim = full.removeprefix(f"{name}.")
        if claim == full:
            errors.append(f"{full}: a claim must be in the namespace {name}")
        elif is_prop != "true":
            errors.append(f"{full}: a numbered claim must have type Prop, with no parameters")
        elif number == "-" or number in claims:
            errors.append(f"{full}: the docstring needs its own row number, as in 'K4.'")
        else:
            claims[number] = claim
    if not claims:
        errors.append(f"{name}: Lean listed no claims")
    listed = {number: claim for number, (claim, _) in english.items()}
    for number in sorted(claims.keys() | listed.keys()):
        if claims.get(number) != listed.get(number):
            errors.append(f"{name} {number}: Statements.lean has {claims.get(number)}, "
                          f"the READMEs have {listed.get(number)}")

    reports = dict(re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", run.stdout))
    clean = set(re.findall(r"'([\w.]+)' does not depend on any axioms", run.stdout))
    for _, proof in english.values():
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
        print(f"{name}: {len(claims)} claims match their rows and proofs "
              "and use only the standard axioms")
    return errors


FILES = ("Statements.lean", "Main.lean", "README.md", "README.zh-CN.md")
folders = sorted(p for p in (ROOT / "ClassicsLean4").iterdir() if p.is_dir())
problems = [] if folders else ["no folders found"]
for folder in folders:
    missing = [f"{folder.name}: {f} is missing" for f in FILES if not (folder / f).is_file()]
    problems += missing or check(folder)
print("\n".join(problems), file=sys.stderr)
sys.exit(bool(problems))

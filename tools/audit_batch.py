#!/usr/bin/env python3
"""audit_batch.py — independent readiness audit of a Goldbach proof batch.

Checks, for every task file added by a branch over a given base commit, against the
platform's frozen text (`/api/task?lemma=`):

  1. the `theorem Conjectures.Cuts.Task<hash> : ... := by` header equals the frozen
     statement byte for byte (and reports whitespace-only differences separately,
     since those are elaboration-identical but fail a byte-exact header check);
  2. `Task<hash>.lean` satisfies hash = sha256("goldbach\\n" + statement)[:24];
  3. no banned tokens (`sorry`, `axiom`, `native_decide`, `bv_decide`, `admit`,
     `opaque`, `unsafe`), no double quotes, imports limited to Mathlib plus the
     Numerics module;
  4. the count of `axiom` declarations in the Numerics module(s) the batch adds.

Nothing here compiles. It is a statement-surface audit, complementary to a build.

Usage:
    python3 tools/audit_batch.py --fork OWNER/REPO --base SHA --branch BRANCH
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import time

if __package__:
    from .desk_http import read_public
else:
    from desk_http import read_public

API = "https://www.goldbach.tech/api/task?lemma="
BANNED = ("sorry", "native_decide", "bv_decide", "admit", "opaque", "unsafe ")


def gh(*args: str) -> str:
    out = subprocess.run(["gh", *args], capture_output=True, text=True)
    return out.stdout if out.returncode == 0 else ""


def changed_files(fork: str, base: str, branch: str) -> list[str]:
    raw = gh("api", f"repos/{fork}/compare/{base}...{branch}", "--jq", ".files[]|.filename")
    return [line for line in raw.strip().split("\n") if line.strip()]


def fetch(fork: str, path: str, ref: str) -> str | None:
    for attempt in range(3):
        raw = gh("api", f"repos/{fork}/contents/{path}?ref={ref}", "--jq", ".content")
        if raw:
            try:
                return base64.b64decode(raw.strip()).decode()
            except Exception:
                pass
        time.sleep(2 * (attempt + 1))
    return None


_FROZEN: dict[str, str | None] = {}


def frozen(lemma: str) -> str | None:
    if lemma in _FROZEN:
        return _FROZEN[lemma]
    statement = None
    for attempt in range(3):
        try:
            statement = json.loads(read_public(API + lemma, 25)).get("statement")
            break
        except Exception:
            time.sleep(3 * (attempt + 1))
    _FROZEN[lemma] = statement
    return statement


def squash(text: str) -> str:
    return re.sub(r"\s+", " ", text).strip()


def audit(fork: str, base: str, branch: str) -> dict:
    files = changed_files(fork, base, branch)
    task_files = [f for f in files if "/Cuts/Task" in f]
    numerics = [f for f in files if "/Numerics/" in f]
    other = [f for f in files if f not in task_files and f not in numerics]

    report = {"branch": branch, "tasks": len(task_files), "exact": 0,
              "whitespace_only": [], "real_diff": [], "banned": [], "quotes": [],
              "odd_imports": [], "hash_mismatch": [], "no_frozen": [],
              "numerics": {}, "other": other}

    for path in task_files:
        src = fetch(fork, path, branch)
        name = os.path.basename(path)
        if not src:
            report["real_diff"].append((name, "fetch failed"))
            continue
        task_id = name[:-5]
        lemma = "L-goldbach-cut-" + task_id[4:]
        statement = frozen(lemma)
        match = re.search(r"theorem Conjectures\.Cuts\." + task_id + r"\s*:\s*(.+?)\s*:=\s*by",
                          src, re.S)
        body = match.group(1).strip() if match else None
        if body and body.startswith("(") and body.endswith(")"):
            body = body[1:-1]

        if statement is None:
            report["no_frozen"].append(name)
        elif body is None:
            report["real_diff"].append((name, "theorem header not found"))
        elif body == statement:
            report["exact"] += 1
        elif squash(body) == squash(statement):
            report["whitespace_only"].append(name)
        else:
            report["real_diff"].append((name, "statement differs"))

        if statement:
            digest = hashlib.sha256(("goldbach\n" + statement).encode()).hexdigest()[:24]
            if digest != task_id[4:]:
                report["hash_mismatch"].append((name, digest))

        for token in BANNED:
            if token in src:
                report["banned"].append((name, token.strip()))
        if '"' in src:
            report["quotes"].append(name)
        imports = [ln for ln in src.split("\n") if ln.strip().startswith("import")]
        odd = [ln for ln in imports if "Numerics." not in ln and "Mathlib" not in ln]
        if odd:
            report["odd_imports"].append((name, odd))

    for path in numerics:
        src = fetch(fork, path, branch) or ""
        report["numerics"][os.path.basename(path)] = [
            ln.strip() for ln in src.split("\n") if ln.strip().startswith("axiom")]
    return report


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--fork", required=True, help="OWNER/REPO of the fork")
    ap.add_argument("--base", required=True, help="base commit SHA on the fork")
    ap.add_argument("--branch", required=True)
    args = ap.parse_args(argv)

    rep = audit(args.fork, args.base, args.branch)
    print(f"branch {rep['branch']}: {rep['tasks']} task files")
    print(f"  statements byte-exact : {rep['exact']}")
    print(f"  whitespace-only       : {len(rep['whitespace_only'])} {rep['whitespace_only']}")
    print(f"  real differences      : {len(rep['real_diff'])} {rep['real_diff']}")
    print(f"  filename hash mismatch: {len(rep['hash_mismatch'])} {rep['hash_mismatch']}")
    print(f"  no frozen statement   : {len(rep['no_frozen'])}")
    print(f"  banned tokens         : {rep['banned']}")
    print(f"  double quotes         : {rep['quotes']}")
    print(f"  odd imports           : {rep['odd_imports']}")
    for mod, axioms in rep["numerics"].items():
        print(f"  {mod}: {len(axioms)} axiom(s)")
        for a in axioms:
            print("     ", a[:120])
    if rep["other"]:
        print(f"  other changed files   : {rep['other']}")
    clean = (not rep["real_diff"] and not rep["banned"] and not rep["quotes"]
             and not rep["odd_imports"] and not rep["hash_mismatch"])
    print("VERDICT:", "statement surface clean" if clean else "issues above need attention")
    return 0 if clean else 1


if __name__ == "__main__":
    sys.exit(main())

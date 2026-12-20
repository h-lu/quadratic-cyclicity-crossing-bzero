"""Export the principal proofs locally and replay them with the pinned toolchain.

Run after ./check.sh. Each invocation creates a separate directory in build/.
No checker is given an existing Lean project or any precompiled libraries.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parent
TARGETS = (
    "CrossZero.main_theorems",
    "CrossZero.theorem1",
    "CrossZero.theorem1_sequence",
    "CrossZero.theorem1_orbits",
    "CrossZero.theorem2",
    "CrossZero.theorem2_orbits",
    "CrossZero.theorem3",
    "CrossZero.theorem3_path",
    "CrossZero.theorem3_orbits",
    "CrossZero.Transition.Diagram.returns",
    "CrossZero.theorem4",
    "CrossZero.theorem4_orbits",
    "CrossZero.theorem21",
    "CrossZero.theorem21_orbits",
    "CrossZero.theorem21_passages",
    "CrossZero.theorem25",
    "CrossZero.theorem25_orbits",
    "CrossZero.N_by_returns",
    "CrossZero.Cusp.triple_coordinate",
    "CrossZero.Cusp.Cycle.returns",
    "CrossZero.Transition.Nondegenerate.returns",
)
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
KERNELS = {
    "paranoid": ("leanchecker-paranoid", "--silent", "--from-export", "main.ndjson"),
    "lean4lean": ("lean4lean", "--import", "main.ndjson"),
    "nanoda": ("nanoda_bin", "nanoda.json"),
    "con-leche": ("con-leche", "--verified", "--jobs=2", "main.ndjson"),
    "con-ron": ("con-ron", "--verified", "--jobs=2", "main.ndjson"),
}


def inspect_export(path):
    """Check that every requested name occurs as a theorem with a proof.

    Only index names that are prefixes of targets or permitted axioms.
    The Lean 4.36 exporter emits the name table and declarations in order.
    The checkers below read all expressions and check the proof terms.
    """
    prefixes = {()}
    for full_name in TARGETS + AXIOMS:
        parts = tuple(full_name.split("."))
        prefixes.update(parts[:i] for i in range(1, len(parts) + 1))
    names = {0: ()}
    found = set()
    axioms = set()
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        header = next(stream)
        sha.update(header)
        meta = json.loads(header)["meta"]
        if meta["format"]["version"] != "3.1.0" or meta["lean"]["version"] != "4.36.0":
            raise ValueError(f"Unexpected export header {meta}")
        print("Export", meta, flush=True)
        for line in stream:
            sha.update(line)
            if line.startswith(b'{"in":'):
                row = json.loads(line)
                entry = row.get("str")
                if entry and entry["pre"] in names:
                    name = names[entry["pre"]] + (entry["str"],)
                    if name in prefixes:
                        names[row["in"]] = name
            elif line.startswith(b'{"axiom":'):
                row = json.loads(line)["axiom"]
                name = ".".join(names.get(row["name"], ()))
                if name not in AXIOMS or row["isUnsafe"]:
                    raise ValueError(f"Unexpected axiom {row} {name}")
                axioms.add(name)
            elif line.startswith(b'{"thm":'):
                row = json.loads(line)["thm"]
                if row["name"] in names:
                    name = ".".join(names[row["name"]])
                    if name in TARGETS and isinstance(row.get("value"), int):
                        found.add(name)
    if found != set(TARGETS):
        raise ValueError(f"Missing proofs {sorted(set(TARGETS) - found)}")
    if axioms != set(AXIOMS):
        raise ValueError(f"Unexpected axiom set {axioms}")
    print("SHA256", sha.hexdigest(), flush=True)
    print(f"Found {len(found)} requested theorems. Axioms {sorted(axioms)}", flush=True)


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", nargs="+", choices=KERNELS, help="Run selected checkers")
    args = parser.parse_args()
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    (ROOT / "build").mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="export-", dir=ROOT / "build"))
    print("Local export directory", out.relative_to(ROOT), flush=True)
    path = out / "main.ndjson"
    with path.open("wb") as stream:
        subprocess.run(["lake", "env", "leanexport", "CrossZero", "--", *TARGETS],
                       cwd=ROOT, stdout=stream, check=True)
    inspect_export(path)
    # Nanoda opens its pretty-printer output in append mode.
    (out / "nanoda.txt").touch()
    (out / "nanoda.json").write_text(json.dumps({
        "export_file_path": path.name,
        "permitted_axioms": AXIOMS,
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": ["CrossZero.main_theorems"],
        "pp_output_path": "nanoda.txt",
        "pp_options": {"proofs": False},
        "print_success_message": True,
    }, indent=2) + "\n")
    failed = []
    for name in args.only or KERNELS:
        exe, *flags = KERNELS[name]
        print("Running", exe, *flags, flush=True)
        start = time.monotonic()
        with (out / f"{name}.log").open("wb") as log:
            proc = subprocess.run([Path(prefix) / "bin" / exe, *flags], cwd=out,
                                  stdout=log, stderr=subprocess.STDOUT)
        elapsed = time.monotonic() - start
        print(f"{name} exit {proc.returncode} in {elapsed:.1f}s", flush=True)
        if proc.returncode != 0:
            failed.append(name)
    if failed:
        raise SystemExit(f"Failed checkers {failed}. See {out} for logs.")
    print("All selected proof replays passed.", flush=True)


if __name__ == "__main__":
    run()

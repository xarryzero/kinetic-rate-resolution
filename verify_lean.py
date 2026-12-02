"""Recompile the project proof sources and check every theorem's reported axioms.

Fresh checkout (Git, Python >=3.9 and Elan/Lake on PATH):
    python verify_lean.py
Reuse an already built Lake project with exactly the same dependencies:
    python verify_lean.py --lake-env PATH_TO_PROJECT
Use --lake-bin for a particular Lake executable. Output goes to stdout.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
SOURCES = (
    "baseline/lean/Transverse.lean",
    "baseline/lean/CollisionProfiles.lean",
    "baseline/lean/DesignTail.lean",
    "cert/GridCertificate.lean",
    "irregular/ExpZeros.lean",
    "cluster/ExponentialZeros.lean",
    "matrix/PointGram.lean",
    "matrix/AnchorEnergy.lean",
    "formal/T1.lean",
    "formal/T2.lean",
    "formal/T3.lean",
    "formal/TwoReadings.lean",
    "formal/NodalRecovery.lean",
    "formal/RealNodes.lean",
    "formal/PhysicalBasis.lean",
    "formal/PhysicalLaw.lean",
    "formal/Acceptance3.lean",
    "formal/CompleteThird.lean",
    "formal/T2Nonvacuity.lean",
    "formal/PaperCore.lean",
    "formal/BoundarySigns.lean",
    "formal/CompleteFirst.lean",
    "formal/T2Primal.lean",
    "formal/CompleteSecond.lean",
    "formal/RateCoordinates.lean",
    "formal/T2Bounds.lean",
    "formal/T2Gram.lean",
    "research/WindowCertificate.lean",
    "research/ThreeAtom.lean",
    "research/TrialEnergy.lean",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(f"{args[0]} exited {result.returncode}\n{result.stdout}")
    return result.stdout.strip()


def without_comments(source):
    # Preserve newlines, including inside nested Lean block comments.
    depth = 0
    chars = []
    i = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif not depth and source.startswith("--", i):
            i = source.find("\n", i)
            if i < 0:
                break
        else:
            chars.append(source[i] if not depth or source[i] == "\n" else " ")
            i += 1
    if depth:
        raise RuntimeError("Unterminated Lean comment")
    return "".join(chars)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake-env", type=Path, help="precompiled project with the same lockfile revisions")
    parser.add_argument("--lake-bin", default="lake", help="Lake executable, e.g. a toolchain's bin/lake.exe")
    options = parser.parse_args()
    cache_project = options.lake_env.resolve() if options.lake_env else ROOT
    lake = options.lake_bin
    env = os.environ.copy()
    if lake != "lake":
        lake = str(Path(lake).resolve())
        env["PATH"] = str(Path(lake).parent) + os.pathsep + env.get("PATH", "")
    expected = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    print("Independent Lean source and axiom audit")
    print("Toolchain specification:", toolchain)
    print("Mode:", "reuse verified dependency build" if options.lake_env else "local pinned Lake project")
    if not options.lake_env:
        print("Preparing pinned mathlib cache")
        run([lake, "exe", "cache", "get"], ROOT, env)
    version = run([lake, "env", "lean", "--version"], cache_project, env)
    if f"version {toolchain.rsplit(':v', 1)[-1]}," not in version:
        raise RuntimeError(f"Toolchain mismatch: {version}")
    print(version)
    print(run([lake, "--version"], cache_project, env))
    for package in expected["packages"]:
        location = cache_project / ".lake" / "packages" / package["name"]
        revision = run(["git", "rev-parse", "HEAD"], location, env)
        if revision != package["rev"]:
            raise RuntimeError(f"{package['name']}: expected {package['rev']}, found {revision}")
        dirty = run(["git", "status", "--porcelain", "--untracked-files=no"], location, env)
        if dirty:
            raise RuntimeError(f"{package['name']}: tracked dependency files modified\n{dirty}")
        print(f"Dependency {package['name']} {revision} (tracked checkout clean)")

    tracked = {Path(relative).stem: relative for relative in SOURCES}
    actual = {path.relative_to(ROOT).as_posix() for path in (ROOT / "formal").glob("*.lean")}
    if actual != {p for p in SOURCES if p.startswith("formal/")}:
        raise RuntimeError("Formal library inventory differs from audited source list")
    # A cached external library is reusable. A local proof import must be rebuilt
    # from these exact project sources before any dependent source is checked.
    local_imports = set()
    for relative in SOURCES:
        path = ROOT / relative
        twin = cache_project / relative
        if not twin.is_file() or twin.read_bytes() != path.read_bytes():
            raise RuntimeError(f"{relative}: independent copy differs from audited source")
        code = without_comments(path.read_text(encoding="utf-8-sig"))
        local_imports.update(module for module in re.findall(r"(?m)^import\s+(\S+)\s*$", code)
                             if module in tracked)
    if local_imports:
        print("Rebuilding local source imports:", ", ".join(sorted(local_imports)))
        run([lake, "build", *sorted(local_imports)], cache_project, env)
    total = 0
    definition_total = 0
    for relative in SOURCES:
        path = ROOT / relative
        data = path.read_bytes()
        code = without_comments(data.decode("utf-8-sig"))
        forbidden = re.search(r"\b(?:sorry|admit|axiom|axioms|unsafe|native_decide|implemented_by)\b",
                              re.sub(r"(?m)^\s*#print\s+axioms\s+[\w.]+\s*$", "", code))
        if forbidden:
            raise RuntimeError(f"{relative}: forbidden source token {forbidden.group()}")
        imports = re.findall(r"(?m)^import\s+(\S+)\s*$", code)
        if not imports or any(not (name.startswith("Mathlib.") or name in tracked) for name in imports):
            raise RuntimeError(f"{relative}: unexpected source import")
        # Later proof sections may reopen the same namespace.
        namespaces = re.findall(r"(?m)^namespace\s+(\w+)\s*$", code)
        if set(namespaces) != {path.stem}:
            raise RuntimeError(f"{relative}: update namespace accounting")
        declared = {path.stem + "." + name for name in
                    re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([\w']+)\b", code)}
        requested = re.findall(r"(?m)^#print\s+axioms\s+([\w.]+)\s*$", code)
        audited_defs = {"RateCoordinates.physicalEquiv"} if path.stem == "RateCoordinates" else set()
        definitions = {path.stem + "." + name for name in
                       re.findall(r"(?m)^\s*(?:noncomputable\s+)?def\s+(\w+)", code)}
        expected_reports = declared | audited_defs
        if (not declared or not audited_defs <= definitions or set(requested) != expected_reports
                or len(requested) != len(expected_reports)):
            raise RuntimeError(f"{relative}: #print axioms coverage mismatch for declarations")
        print(f"\n{relative} SHA256 {hashlib.sha256(data).hexdigest()}")
        print("Command: lake env lean -DwarningAsError=true", relative)
        result = run([lake, "env", "lean", "-DwarningAsError=true", str(path)], cache_project, env)
        print(result)
        report = re.findall(r"'([\w.]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
        if {name for name, _ in report} != expected_reports or len(report) != len(expected_reports):
            raise RuntimeError(f"{relative}: missing or duplicate kernel axiom reports")
        for name, axioms in report:
            used = {a.strip() for a in axioms.split(",") if a.strip()}
            if used - ALLOWED_AXIOMS:
                raise RuntimeError(f"{name}: unexpected axioms {used - ALLOWED_AXIOMS}")
        definition_total += len(audited_defs)
        total += len(declared)
        print(f"PASS. {len(declared)} theorem declarations checked.")
    print(f"\nPASS. Recompiled {len(SOURCES)} files and audited all {total} theorem declarations.")
    print(f"Also audited {definition_total} named measurable-equivalence definition.")
    print("Allowed Lean axioms: Classical.choice, Quot.sound, propext.")
    print("Scope: source compilation with pinned, precompiled dependencies; mathematical coverage is documented independently.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as exc:
        print(f"FAIL. {exc}")
        sys.exit(1)

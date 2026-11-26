"""Replay finite-band examples in a temporary directory and compare saved evidence.

Usage: python editorial/replay.py --output replay-record.json
Requires numpy, scipy, reportlab and z3-solver. Use an ordinary interpreter
with assertions enabled for the subsidiary exact-arithmetic programs.
"""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

root = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_suite(work):
    for directory in ("cert", "cluster", "irregular", "matrix"):
        shutil.copytree(root / directory, work / directory,
                        ignore=shutil.ignore_patterns("__pycache__","*.olean"))
    records = []
    def call(*args):
        start = perf_counter()
        result = subprocess.run([sys.executable, *args], cwd=work, capture_output=True,
                                encoding="utf8", check=True)
        records.append({"command":" ".join(args), "seconds":round(perf_counter()-start,3)})
        return result.stdout
    cases = [("cluster/check_nested.py", "cluster/nested_results.json"),
             ("cluster/check_remainder.py", "cluster/nested_remainder.json"),
             ("cluster/check_vanishing.py", "cluster/vanishing_results.json"),
             ("matrix/check_multicenter.py", "matrix/multicenter_results.json"),
             ("irregular/verify_contacts.py", "irregular/contact-results.json"),
             ("cert/tablet_input.py", "cert/tablet.json"),
             ("cert/tablet_exact.py", "cert/tablet-exact.json"),
             ("cert/make_figure.py","cert/resolution.pdf")]
    compared = {}
    for script, artifact in cases:
        call(script)
        # JSON readers on different systems may use different newline conventions.
        if artifact.endswith(".pdf"):
            if not (work/artifact).read_bytes().startswith(b"%PDF-"): raise ValueError(artifact)
        else:
            if json.loads((root/artifact).read_text()) != json.loads((work/artifact).read_text()):
                raise ValueError(artifact)
        compared[artifact]=digest(work/artifact)
    text = call("matrix/reproduce.py","--smt")
    smt = json.loads(text)
    # Each solve has already checked feasibility and the expected exact optimum.
    # An SMT model's atom order and version string are solver-specific.
    def outcomes(d):
        if isinstance(d, dict) and ("lower" in d or "status" in d):
            return tuple(d.get(k) for k in ("status", "lower", "upper"))
        return {k:outcomes(v) for k,v in d.items()}
    assert outcomes(smt)==outcomes(json.loads((root/"matrix/matrix_results.json").read_text()))
    certificates = []
    for path in sorted((root/"cert").glob("*-proof.json")):
        saved = json.loads(path.read_text())
        checked = json.loads(call("cert/check_certificate.py","cert/"+path.name))
        if checked != saved["verified"]:raise ValueError(("saved proof check differs",path.name))
        parts = path.stem.split("-")
        n = int(parts[1]) if parts[1].isdigit() else (256 if parts[0]=="tablet" else 32)
        call("cert/resolve.py","cert/"+parts[0]+".json","--mesh",str(n),"--output","fresh.json")
        fresh = json.loads((work/"fresh.json").read_text())
        fresh_check = json.loads(call("cert/check_certificate.py","fresh.json"))
        if fresh_check!=fresh["verified"]:raise ValueError("generated proof failed")
        original = json.loads((root/"cert"/(parts[0]+".json")).read_text())
        assert original==saved["input"]==fresh["input"]
        assert checked["status"]==fresh_check["status"]
        if checked["status"]=="certified":
            # Coarse legacy grid widths are part of these examples. The regenerated
            # bracket must overlap and reproduce both endpoints within one ppm.
            for endpoint in ("lower","upper"):
                assert (endpoint in checked)==(endpoint in fresh_check)
                if endpoint in checked:
                    assert abs(Fraction(fresh_check[endpoint])-Fraction(checked[endpoint]))<=Fraction(1,10**6)
            if all(k in checked for k in ("lower","upper")):
                assert max(Fraction(d["lower"]) for d in (checked,fresh_check))<=min(Fraction(d["upper"]) for d in (checked,fresh_check))
        certificates.append({"name":path.name, "status":checked["status"], "mesh":n,
                             "nodes":checked.get("grid_nodes"),
                             "previous_bound_match":all(fresh_check.get(k)==checked.get(k)
                                                        for k in ("status","lower","upper")),
                             "lower":checked.get("lower_decimal"),"upper":checked.get("upper_decimal"),
                             "verified_separation":checked.get("separation_margin")})
    return {"runtime":platform.python_version(),"system":platform.system(),
            "artifact_hashes":compared,"smt_entries":list(smt),"certificates":certificates,
            "wall_seconds": records}


if __name__=="__main__":
    if not __debug__:raise SystemExit("Re-run without -O")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--scratch-root",type=Path)
    args=ap.parse_args()
    with tempfile.TemporaryDirectory(dir=args.scratch_root) as tmp:
        record=run_suite(Path(tmp))
    args.output.write_text(json.dumps(record,indent=2)+"\n",encoding="utf8")
    print(len(record["certificates"]), "certificates;", len(record["wall_seconds"]), "runs")


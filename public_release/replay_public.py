"""Rebuild the public scientific analyses after restoring the two source tables.
Use in a fresh extracted public package. Output goes in a separate directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'applications'))
from replay import GROUPS
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--scratch',type=Path)
    args=p.parse_args()
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONUTF8='1')
    required={'cert/shah_reference.csv':'983f3841d73c403de1b58bc3911a634e69d8e9c4e5c4a1e5f6a5b6386ca9f6c3','applications/optical/gate_counts.csv':'1a26aa6033cb400f554097e8ad70700072c0d9bbe514ef94092dc4731904a98b','applications/nmr/echo_windows.csv':'1cbf98b9303dbae3317486006a891ae11de5ed2f2b37de9960dec210fd4e4b56'}
    for name,sha in required.items():
        path=ROOT/name
        if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest()!=sha:
            raise RuntimeError("Restore the source inputs first: "+name)
    report={'source_hashes':required,'programs':[]}
    with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
        work=Path(tmp)
        for folder in ('applications','cert','matrix','research'):
            shutil.copytree(ROOT/folder,work/folder,ignore=shutil.ignore_patterns('__pycache__','*.pyc','*.pdf') if folder!='applications' else shutil.ignore_patterns('__pycache__','*.pyc','*.pdf','*.json'))
        programs=[f'applications/{k}/{name}' for k,files in GROUPS.items() for name in files]
        programs+=['applications/measured_figure.py','research/check_interval.py','research/check_minor_examples.py']
        for name in programs:
            subprocess.run([sys.executable,str(work/name)],cwd=work,env=env,check=True)
            report['programs'].append(name)
        if args.output.exists() and any(args.output.iterdir()):
            raise RuntimeError("Use an empty directory for reproduced results")
        args.output.mkdir(parents=True,exist_ok=True)
        for pth in (work/'applications').rglob('*'):
            if pth.is_file() and pth.suffix in ('.json','.pdf'):
                rel=pth.relative_to(work);target=args.output/rel
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copy2(pth,target)
        (args.output/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__': main()

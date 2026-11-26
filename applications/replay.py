"""Verify frozen evidence and regenerate the application results in a clean directory."""
import argparse
import hashlib
from importlib import metadata
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
from replay_acceptance import assess, data

ROOT=Path(__file__).resolve().parents[1]
GROUPS={
    'design':['benchmark.py','certificate.py','figure.py','sensitivity.py'],
    'optical':['analyse.py','fit_comparison.py','sensitivity.py','gate_selection.py','certify.py'],
    'nmr':['analyse.py','selection_sensitivity.py','check_nmr.py'],
    'tablet':['tablet_calibration.py','tablet_fits.py'],
    'windows':['windows.py','check_windows.py','reference_panel.py','window_figure.py'],
    'transition8':['benchmark.py','nmr_control.py','check.py','figure.py'],
    'priors':['solve_priors.py','check_priors.py']
}
ARCHIVE_CHECKERS=['design/certificate.py','optical/certify.py','nmr/check_nmr.py',
                  'windows/check_windows.py','windows/reference_panel.py','transition8/check.py','priors/check_priors.py']
FIGURES=['applications/measured-curves.pdf','applications/design/phase-map.pdf',
         'applications/windows/window-resolution.pdf','applications/transition8/collapse.pdf']

def verify_integrity():
    manifest=data(ROOT/'reproduction'/'input-code-archive-sha256.json')
    for name,wanted in manifest.items():
        actual=hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
        if actual!=wanted: raise ValueError('Archived bytes differ: '+name)
    return len(manifest)

def run(root,relative,log,env):
    start=time.perf_counter()
    proc=subprocess.run([sys.executable,str(root/relative)],cwd=root,capture_output=True,text=True,encoding='utf-8',errors='replace',env=env)
    if proc.returncode:raise RuntimeError(relative+'\n'+proc.stdout+'\n'+proc.stderr)
    log.append(dict(program=relative,seconds=round(time.perf_counter()-start,3)))

def replay(args):
    env=dict(os.environ,PYTHONUTF8='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    log=dict(versions={'python':platform.python_version(),**{k:metadata.version(k) for k in ['numpy','scipy','matplotlib','z3-solver']}},
             archive_files_hashed=verify_integrity(),archive_checks=[],regeneration=[],comparisons={})
    for checker in ARCHIVE_CHECKERS:
        run(ROOT,'applications/'+checker,log['archive_checks'],env)
    if not args.archive_only:
        with tempfile.TemporaryDirectory(dir=args.scratch) as tmp:
            clone=Path(tmp)
            # The generators start from code and measurement tables. No application
            # certificate, proposed fit or plot from the archive is copied.
            shutil.copytree(ROOT/'applications',clone/'applications',ignore=shutil.ignore_patterns('__pycache__','*.pyc','*.json','*.pdf'))
            for name in ('cert','matrix'):
                shutil.copytree(ROOT/name,clone/name,ignore=shutil.ignore_patterns('__pycache__','*.pyc','*.pdf'))
            for group,scripts in GROUPS.items():
                for script in scripts:run(clone,'applications/'+group+'/'+script,log['regeneration'],env)
                archived={p.name for p in (ROOT/'applications'/group).glob('*.json')}
                fresh={p.name for p in (clone/'applications'/group).glob('*.json')}
                assert archived==fresh,(group,archived^fresh)
                for name in sorted(archived):
                    relative=group+'/'+name
                    log['comparisons'][relative]=assess(relative,data(ROOT/'applications'/relative),data(clone/'applications'/relative))
            run(clone,'applications/measured_figure.py',log['regeneration'],env)
            for name in FIGURES:assert (clone/name).read_bytes().startswith(b'%PDF-'),name
            log['regenerated_figures']=FIGURES
    args.output.write_text(json.dumps(log,indent=2)+'\n',encoding='utf8')
    print('PASS. Verified archived evidence; regenerated',len(log['regeneration']),'programs;',len(log['comparisons']),'result files.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--scratch',type=Path)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--archive-only',action='store_true')
    replay(parser.parse_args())

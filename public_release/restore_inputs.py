"""Restore the two source-specific inputs that are obtained from their depositors.
For offline use give --optical-dir PATH and --tablet-rdata PATH.
Additional tablet reader: python -m pip install -r public_release/requirements-inputs.txt
"""
import argparse
import csv
import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
TABLET_URL = "https://raw.githubusercontent.com/cran/disprofas/c7aebfa311fb5d29cab7ff09a85f0ce2f5f431d0/data/dip2.RData"
TABLET_SOURCE = "618c74ee1fcf7327c8908e3a9e21dce41a9eba27de0fba48ec2bfdad834cb443"
EXPECTED = {
    "cert/shah_reference.csv": "983f3841d73c403de1b58bc3911a634e69d8e9c4e5c4a1e5f6a5b6386ca9f6c3",
    "applications/optical/gate_counts.csv": "1a26aa6033cb400f554097e8ad70700072c0d9bbe514ef94092dc4731904a98b",
}
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def restore(args):
    import pyreadr
    with tempfile.TemporaryDirectory() as tmp:
        temp = Path(tmp)
        source = args.tablet_rdata
        if source is None:
            source = temp / 'dip2.RData'
            with urlopen(TABLET_URL, timeout=90) as response:
                source.write_bytes(response.read())
        if sha(source) != TABLET_SOURCE:
            raise RuntimeError("Unexpected tablet deposit version")
        table = pyreadr.read_r(str(source))['dip2']
        columns = ['type','tablet','batch','t.0','t.30','t.60','t.90','t.180']
        rows = table.loc[table['type']=='Reference',columns].copy()
        rows['tablet'] = rows['tablet'].astype(int)
        rows = rows.sort_values('tablet')
        if list(rows['tablet'])!=list(range(1,13)):
            raise RuntimeError("Reference batch or unit identifiers changed")
        with (temp/'tablets.csv').open('w',newline='',encoding='utf8') as stream:
            out = csv.writer(stream,lineterminator='\n')
            out.writerow(columns)
            for _,row in rows.iterrows():
                out.writerow([row['type'],int(row['tablet']),row['batch'],*(format(float(row[k]),'g') for k in columns[3:])])
        cmd=[sys.executable,str(ROOT/'applications/optical/extract_histograms.py'),'--output',str(temp/'gates.csv')]
        if args.optical_dir:
            cmd.extend(['--source-dir',str(args.optical_dir)])
        subprocess.run(cmd,check=True)
        for key, filename in zip(EXPECTED, ['tablets.csv','gates.csv']):
            if sha(temp/filename)!=EXPECTED[key]:
                raise RuntimeError("Restored table differs from the scientific input: "+key)
        for key,filename in zip(EXPECTED,['tablets.csv','gates.csv']):
            target=ROOT/key
            if target.exists() and sha(target)!=EXPECTED[key]:
                raise RuntimeError("An existing local input differs: "+key)
            target.parent.mkdir(exist_ok=True,parents=True)
            if not target.exists():
                target.write_bytes((temp/filename).read_bytes())
            print("Verified",key,sha(target))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--optical-dir',type=Path)
    p.add_argument('--tablet-rdata',type=Path)
    restore(p.parse_args())

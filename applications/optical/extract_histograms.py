"""Re-extract the measured-mixture gates from Kaye et al.'s public MATLAB files."""
import argparse
import csv
import hashlib
import tempfile
from pathlib import Path
from urllib.request import urlopen
import numpy as np
from scipy.io import loadmat

HERE = Path(__file__).resolve().parent
BASE = 'https://raw.githubusercontent.com/bryankaye1/bayesian-analysis-of-fluorescent-lifetime-data/f0db816995ea2aede852547dee251d82be36492e/low_photon/'
SOURCE = {
    'currentIRF.mat': '0714ef383081ee6ce820bb832a1344282a4fcb7ee28d7513f3d78527f946b23d',
    'sampled_decay_counts50to100000_300samples.mat': '1e0388f75840e3be8738728e6b0206aa53922729af4772702799d5388f0f8d25',
}

def extract(cache, out):
    for name, expected in SOURCE.items():
        path = cache/name
        if not path.exists():
            with urlopen(BASE + name, timeout=60) as src:
                path.write_bytes(src.read())
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError(f'Source hash mismatch: {name}')
    irf = loadmat(cache/'currentIRF.mat', squeeze_me=True)
    t, pulse = irf['time'], irf['decay']
    assert np.allclose(t, np.arange(1,4097)*10.0067148/4096, rtol=0, atol=1e-12)
    assert np.flatnonzero(pulse).max() == 1226 and pulse.min() == 0
    data = loadmat(cache/'sampled_decay_counts50to100000_300samples.mat')['sampled_decay']
    assert data.shape == (4096,11,300)
    with out.open('w', encoding='utf-8', newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(['sample_photons','draw']+[f'gate_{j}' for j in range(10)])
        for j,n in [(8,12800),(10,100000)]:
            assert np.all(data[:,j,:].sum(axis=0)==n)
            gates = data[1280:3840,j,:].reshape(10,256,300).sum(axis=1)
            for r,col in enumerate(gates.T):
                writer.writerow([n,r+1,*map(int,col)])

if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-dir', type=Path)
    p.add_argument('--output',type=Path,default=HERE/'gate_counts.csv')
    args=p.parse_args()
    if args.source_dir:
        extract(args.source_dir,args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            extract(Path(tmp),args.output)

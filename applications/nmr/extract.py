"""Recover the unmodified voltage rows used from the pinned ARTS v2 workbook."""
import argparse, csv, hashlib, io, urllib.request
from pathlib import Path
from openpyxl import load_workbook

BASE=Path(__file__).resolve().parent
URL="https://raw.githubusercontent.com/ARTS-Laboratory/Dataset-time-domain-NMR-hydrocarbon-and-fuel-relaxometry/b42b70089bf97f75e3062b1487f77cd35e85f800/v2/data/validationData.xlsx"
NAMES=["toluene","n-butylcyclohexane","iso-octane","iso-cetane"]
OFFSETS=tuple(400*j for j in range(10))
def main():
    p=argparse.ArgumentParser();p.add_argument('--workbook',type=Path)
    p.add_argument('--output',type=Path,default=BASE/'echo_windows.csv')
    args=p.parse_args()
    raw=args.workbook.read_bytes() if args.workbook else urllib.request.urlopen(URL,timeout=90).read()
    assert hashlib.sha256(raw).hexdigest()=="821c46568fd46f2843276c4785447f9c086e89d3bfeea5ee758f88f48fd8a5db"
    sheet=load_workbook(io.BytesIO(raw),read_only=True,data_only=True)["hydrocarbons"]
    rows=list(sheet.values)
    with args.output.open('w',newline='',encoding='utf-8') as f:
        writer=csv.writer(f);writer.writerow(['sample','offset','excel_row','time_s','rep1','rep2','rep3','rep4','rep5'])
        for name in NAMES:
            col=rows[1].index(name)
            assert tuple(rows[2][col:col+5])==(1,2,3,4,5)
            for lag in OFFSETS:
                for k in range(40+lag,56+lag):
                    row=rows[3+k]
                    assert abs(row[1]-k*5/3955)<1e-13
                    writer.writerow([name,lag,k+4,row[1],*row[col:col+5]])
if __name__=='__main__':main()

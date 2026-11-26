"""Create a two-tail public tablet query using exact reported sample means."""
import csv
from fractions import Fraction as F
from pathlib import Path
import json
here=Path(__file__).resolve().parent
with (here/"shah_reference.csv").open() as f:
    rows=list(csv.DictReader(f))
assert len(rows)==12
times=(30,60,90,180)
mean=[1-sum(F(r[f"t.{t}"]) for r in rows)/1200 for t in times]
width=F("0.032")
data=dict(times=list(times),lower=[str(m-width) for m in mean],
          upper=[str(m+width) for m in mean],
          target=[["0","0.008"],["0.032",None]])
(here/"tablet.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")

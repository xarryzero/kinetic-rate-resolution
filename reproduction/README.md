# Reproducing the numerical results

The reference run used 64-bit Windows and CPython 3.12.14 with SciPy 1.18.1. A second environment used CPython 3.11.18 with SciPy 1.15.3. The lock files specify both environments. The upstream R-format reading table requires the additional [input reader dependencies](../public_release/requirements-inputs.txt).

From the project root, with Python assertions enabled:

```sh
python -m pip install -r reproduction/requirements-py312.txt -r public_release/requirements-inputs.txt
python public_release/restore_inputs.py
python public_release/replay_public.py --output reproduced
python editorial/replay.py --output mathematical-replay.json
python research/check_interval.py
python research/check_minor_examples.py
```

The restoration command accepts `--optical-dir` and `--tablet-rdata` for exact local source copies. It verifies each reconstructed input against a pinned digest. The published application replay uses a clean working directory and verifies regenerated certificate inequalities and primal witnesses. Use the alternate requirements file with Python 3.11 if desired. The public archive supplies the NMR reading table, the original analyses and source acquisition instructions. See [rights by source](../public_release/RIGHTS.md), [application replay](../public_release/source-restored-replay.json) and [the mathematical replay](../public_release/mathematical-replay.json).

Run `python verify_lean.py` with the locked Lean toolchain and pinned mathlib. The [statement map](../THEOREM_LEAN_MAP.md) names the three theorem declarations and the two supplemental proof files.

# Public preprint and reproduction materials

**v1.0 · Scientific baseline phase8-v2**

**How much rate heterogeneity can finite kinetic data hide?** Kaizhe Zhang, School of Energy and Environment, City University of Hong Kong, Hong Kong SAR, China.

Read manuscript.pdf, supplement.pdf and the two-page research overview in `editorial/Phase8v2-overview.pdf`. RIGHTS.md in public_release/ identifies the author licences, the source-specific voltage records and the measured datasets that are obtained from their depositors. The public package is prepared for distribution. It carries no repository DOI or claim of deposit.

## Run the public reproduction

Use a fresh Python 3.12 environment and the pinned requirements. All commands start in the extracted package root. Python assertions must be enabled. Network access is used only to acquire dependencies or source measurements. For local copies of the source measurements, restore_inputs.py also accepts --optical-dir and --tablet-rdata.

~~~sh
python -m pip install -r reproduction/requirements-py312.txt
python -m pip install -r public_release/requirements-inputs.txt
python public_release/restore_inputs.py
python public_release/replay_public.py --output my-results
python editorial/replay.py --output mathematical-results.json
python research/check_interval.py
python research/check_minor_examples.py
~~~

The input reader reconstructs the two measurement tables and checks their SHA-256 digests. The replay starts in a clean directory, regenerates the windows, fits and figures, and checks all proposed distributions and continuous certificate inequalities using the accompanying readers. The numerical figures and fits are original derived work. For the mathematical examples use the precomputed exact reference certificates in cert/, cluster/, matrix/ and irregular/ and their independent readers. The proof and computational reports specify the evidence for individual statements.

## Verify the proofs and build the paper

The theorem correspondence is in THEOREM_LEAN_MAP.md. Install the version in lean-toolchain, then run the following commands. Compilation fetches pinned mathlib dependencies in a fresh project.

~~~sh
python verify_lean.py
lake env lean -DwarningAsError=true research/WindowCertificate.lean
lake env lean -DwarningAsError=true research/ThreeAtom.lean
tectonic manuscript.tex
tectonic supplement.tex
~~~

The three main proofs cover the full statements and hypotheses. The two supplementary Lean files check the window-transfer inequality, the four-reading example and its positive three-atom construction in the translated physical coordinate. Range interpretation, probability calibration and external source provenance have separate checks. SHA256SUMS.txt inventories the exact files supplied in this archive.

The phase8-v2 release test restored the optical and dissolution tables from the original MATLAB files and CRAN RData deposit. The reader verified their archived SHA-256 values and the included NMR table. In a clean working directory the application suite then ran 27 programs, produced 20 numerical records and generated four figures. These runs include the fixed-lifetime comparison for both photon budgets, its ±1% stress test, the three-atom construction and the introductory worked example. A separate run completed 45 mathematical operations and verified 12 certificates. The execution records are `public_release/source-restored-replay.json` and `public_release/mathematical-replay.json`.

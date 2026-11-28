# Kinetic rate resolution

[![Zenodo preprint DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24566956.svg)](https://doi.org/10.5281/zenodo.24566956)

**How much rate heterogeneity can finite kinetic data hide?**  
[Kaizhe Zhang](https://orcid.org/0009-0007-5676-122X)  
School of Energy and Environment  
City University of Hong Kong, Hong Kong SAR, China  
kaizzhang9-c@my.cityu.edu.hk

Preprint version **1.0**, based on the frozen **phase8-v2** research version.

Zhang, K. (2026). *How much rate heterogeneity can finite kinetic data hide?* (Version 1.0) [Preprint]. Zenodo. DOI: [10.5281/zenodo.24566956](https://doi.org/10.5281/zenodo.24566956).

**Download from the Zenodo preprint record**

[Preprint PDF](https://zenodo.org/api/records/24566956/files/Kinetic-Rate-Resolution-v1.0-Manuscript.pdf/content) · [Mathematical supplement PDF](https://zenodo.org/api/records/24566956/files/Kinetic-Rate-Resolution-v1.0-Supplement.pdf/content) · [Public reproduction ZIP](https://zenodo.org/api/records/24566956/files/Kinetic-Rate-Resolution-v1.0-Reproduction.zip/content)

[Zenodo preprint record](https://doi.org/10.5281/zenodo.24566956) · [Zenodo software archive, v1.0.0](https://doi.org/10.5281/zenodo.24567773) · [Published file checksums](https://zenodo.org/api/records/24566956/files/SHA256SUMS/content)

A decay trace can fit a small number of exponentials even when many different rate distributions match the same readings. This work takes finite sampling times and measurement bands as inputs. It bounds the signal that any compatible positive mixture of first-order decays can place at a prescribed rate or in a chosen lifetime window.

## Results

1. **Finite measurement error.** For a closed target on the compactified rate axis, the maximum hidden mass has both a finite-support construction and a dual certificate. The theorem specifies when a sequence of finite physical mixtures approaches the compactified value or a physical mixture attains it. On the boundary of the measurement body, the unique compact law decides physical feasibility.
2. **One shrinking rate cluster.** For a fixed design with at least twice as many distinct positive sample times as reference rates, a query near an interior cluster has an explicit mass scale and critical measurement error. The normalized hidden mass follows the sharp transition `ξ/(1+ξ)` to leading order. Its uniform error bound allows arbitrary relative gaps and shrinking positive weights, for normalized error in a fixed compact subinterval of `(0, ∞)`. A finite physical mixture achieves the lower estimate.
3. **Separated rates and the first correction.** For consecutive readings in the stated small-coupling regime, the optimal reading vector is the alternating corner of the raw measurement box. An exact moment-matrix formula recovers the unique positive quadrature. A signed first correction has a uniform quadratic remainder under the theorem's support and band-width hypotheses.

The physical meaning of these bounds is illustrated with recorded fluorescence and NMR measurements and independently characterized dye lifetimes. The measured noise scale also grounds a separate NMR-inspired benchmark. The supplement includes a four-reading example showing why a window can hide more mass than the best single rate inside it.

- [Preprint](manuscript.pdf), [mathematical supplement](supplement.pdf) and [two-page overview](editorial/Phase8v2-overview.pdf)
- [Manuscript source](manuscript.tex), [supplement source](supplement.tex) and [theorem-to-Lean map](THEOREM_LEAN_MAP.md)
- [Bibliography and comparison with prior work](editorial/Phase8v2-reference-audit.md)

## Reproduce the results

Use CPython 3.12 in a clean environment. Run the commands from the repository root with Python assertions enabled. The [reproduction notes](reproduction/README.md) give the alternate 3.11 lock and further checks.

```sh
python -m pip install -r reproduction/requirements-py312.txt -r public_release/requirements-inputs.txt
python public_release/restore_inputs.py
python public_release/replay_public.py --output reproduced
python editorial/replay.py --output mathematical-replay.json
```

The input reader restores two measured datasets from pinned upstream sources and verifies their hashes. The repository includes the licensed NMR echo excerpt and exact reference certificates. The application replay checks the continuous rate inequalities and feasible distributions and regenerates the reported tables and figures. See [data provenance and rights](public_release/RIGHTS.md).

## Verify the formal proofs

Install the toolchain in [lean-toolchain](lean-toolchain) and run the following commands. The Lean 4 verification covers the complete statements of the three main theorems. Separate supplemental declarations check the window certificate and the algebra of the positive three-atom witness. The compiler and axiom report documents the scope of these checks.

```sh
python verify_lean.py
lake env lean -DwarningAsError=true research/WindowCertificate.lean
lake env lean -DwarningAsError=true research/ThreeAtom.lean
```

Build the paper from the repository root with `tectonic manuscript.tex` and the supplement with `tectonic supplement.tex`. To check the frozen files from a POSIX shell, run `sha256sum -c SHA256SUMS`.

## Research assistance and verification

AI tools assisted with mathematical exploration, candidate derivations, Lean and numerical code, literature discovery, and manuscript drafting and editing. The Lean 4 kernel checked the complete formal statements of the three main theorems. The [theorem-to-Lean map](THEOREM_LEAN_MAP.md) describes the scope of that verification. Separate [reproduction records](reproduction/README.md) document numerical replays and checks of exact or interval certificates.

## Cite and reuse

[CITATION.cff](CITATION.cff) records the preferred paper citation. Cite the preprint DOI [10.5281/zenodo.24566956](https://doi.org/10.5281/zenodo.24566956) for the mathematical and scientific results. For the archived implementation, cite *Kinetic rate resolution: formal proofs and reproduction software*, version 1.0.0, DOI [10.5281/zenodo.24567773](https://doi.org/10.5281/zenodo.24567773).

Original code is available under the [MIT License](LICENSE). The preprint, supplement and original illustrations are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The NMR echo excerpt and its combined Figure 4 adaptation are under CC BY-SA 4.0. Other upstream records retain their respective source terms. [Full licence and data notes](public_release/RIGHTS.md)

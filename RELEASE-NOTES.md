# Kinetic Rate Resolution v1.1.0

This software accompanies Kaizhe Zhang's revised preprint *How much rate heterogeneity can finite kinetic data hide?* The three deterministic resolution theorems retain their original scope.

- The revised proof uses a shared prescribed-node quadrature and root-localization lemma for the two collision theorems. Proposition 4 gives the exact decrease in trial energy after constrained minimization. The combined manuscript contains 37 numbered equations and 55 explicit equation references.
- The new TrialEnergy module verifies the stationary energy decrement, minimality and residual estimate. The default Lean build includes 30 project modules. The audit covers 360 named declarations and 301 generated theorem constants. Its transitive axiom union is propext, Classical.choice and Quot.sound.
- Independent exact-rational readers test the energy identity on 27 configurations and the signed finite-error law on 36 stress cases with nested gaps, fading weights or zero-width channels. The mathematical and application replays also ran under two pinned Python stacks.
- The revised grid guidance states the interior repair hypothesis. Exact boundary data can select a point outside every finite mesh. The physical endpoint and continuum certificates remain part of the analysis.
- The raw photon data are restored from their attributed upstream source. The code is MIT licensed. Original article text and figures use CC BY 4.0; the adapted NMR figure and NMR excerpt retain CC BY-SA 4.0.

[Archived software v1.1.0](https://doi.org/10.5281/zenodo.24757730) · [Versioned paper](https://doi.org/10.5281/zenodo.24757539) · [arXiv version history](https://arxiv.org/abs/2611.36950) · [Software version history](https://doi.org/10.5281/zenodo.24567772) · [Earlier software v1.0.0](https://doi.org/10.5281/zenodo.24567773)

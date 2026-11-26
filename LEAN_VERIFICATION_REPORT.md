# Lean verification of the three main kinetic resolution theorems

The full paper statements are combined in **PaperCore.verified**. Each proof is closed. The proof term depends on the three component theorems and Lean checks all of their transitive dependencies. The individual entrance files are **CompleteFirst.lean**, **CompleteSecond.lean** and **CompleteThird.lean**. The [clause map](THEOREM_LEAN_MAP.md) explains how to read the types against the paper.

| Paper | What the kernel checks |
|---|---|
| Theorem 1, finite-error resolution | Any admissible finite grid of distinct positive times, arbitrary closed physical targets with their compactified closures and arbitrary ordered bands, including exact data. A matched primal atomic probability and global signed majorant attain the compact extrema. The interior, boundary and infeasible cases include physical approximation, the attainment criterion and boundary uniqueness. |
| Theorem 2, the finest scale of a cluster | For each fixed design and transition interval, constants work uniformly over moving weights, query positions and nested spacings. A global upper bound holds for every compatible compactified law. A feasible finite physical distribution with at most r+1 support points attains the matching lower estimate. These two statements prove the sharp asymptotic for the physical supremum. A separate theorem constructs nonempty configurations at every positive multiplicity and transition ratio. |
| Theorem 3, separated rates and the first correction | On the consecutive grid and under the stated uniform small-coupling assumptions, every compatible Borel law obeys the exact inverse-Hankel mass bound. A unique positive physical law supported on r+1 distinct interior sites attains the bound. The normalized mass has the stated signed first correction and a uniform error bounded by a constant times the squared coupling. The proof constructs the roots and weights, proves invertibility, and recovers the original moment bands. |

**Coordinate and specialization checks.** RateCoordinates proves the measurable finite-rate/survival-coordinate bijection for every positive time unit, the transformations of probability mass and integrals, and the moment interpretation for consecutive readings. TwoReadings proves the exact signed two-observation residual and a uniform bound directly. The theorem on the localization of each perturbed root in T3 supplies the localization step for physical recovery.

## Independent replay

The strict replay compiled 27 project source files and audited all 337 theorem and lemma declarations, plus the named measurable-equivalence definition. The joint statement and all three component statements each depend exactly on propext, Classical.choice and Quot.sound.

Lean 4.19.0, compiler commit 6caaee842e94. Mathlib is locked at c44e0c8ee63ca166450922a373c7409c5d26b00b. The lockfile records the revisions of the complete dependency set. The independent build started from a directory without project object files. Its external dependencies were supplied from the pinned mathlib package cache. The source audit checks the version of Lean and each dependency's actual revision and tracked checkout before proceeding. Every audited local source must have the same bytes in the release and the independent project.

- **lake-build.txt** records the build from empty local outputs, including the component entry points and PaperCore.
- **lean-audit.txt** records a second strict compilation of every source with warnings treated as errors. The verifier compares all theorem declarations with explicit axiom queries and the actual kernel reports. It also audits the definition of the measurable equivalence. File hashes and the exact package revisions appear in the log.
- The permitted dependencies are Lean's standard extensionality, classical choice and quotient principles, printed as **propext**, **Classical.choice** and **Quot.sound**. The source audit rejects proof placeholders, project axioms and unchecked native proof shortcuts. Every local formal module appears in the inventory.
- **formal/SEMANTIC_T1.md** and **formal/SEMANTIC_CROSSCHECK.md** compare the formal quantifiers, assumptions, inequalities and constructions with the frozen manuscript. A kernel check establishes the Lean proposition. These separate semantic checks connect the proposition to its scientific interpretation.

Run `python verify_lean.py` in the unpacked release. To reuse a built copy of exactly the same project, run `python verify_lean.py --lake-env PATH`. Use `lake build PaperCore` to check the aggregate proof via its dependencies. The end-to-end claim refers to the three numbered main theorems. Additional appendix results, data transcription, numerical certificates and literature priority have their own evidence. See the [numerical report](public_release/mathematical-replay.json) and [originality audit](editorial/Phase8v2-reference-audit.md).

## Independent Phase 7 rerun

The 27 local Lean source files, three dependency and toolchain files, and the bodies of all three main theorem statements matched phase6-v1 (d7d58ae9746a118d6535c9b3d793663c52fad4cf). Independent per-file compilation against the pinned precompiled dependencies audited 337 theorem/lemma declarations and one measurable-equivalence definition. The only axiom names in the report are propext, Classical.choice and Quot.sound. See editorial/Phase7-lean-replay.txt and applications/check_frozen_core.py. The experimental observation models have separate statistical assumptions and certificate checks.

## Phase 8 independent compilation
The three original statements, seven displayed defining equation environments and six formal LaTeX proof environments match the Phase 7 source. All 27 original Lean sources and the toolchain/Lake locks are byte-identical. A fresh per-file Lean and axiom audit is recorded in editorial/Phase8-lean-replay.txt (337 declarations and one measurable equivalence). research/WindowCertificate.lean is a separate supplemental file. Lean verified ten stated algebraic and expectation inequalities with warnings promoted to errors. The axiom output is research/window-axioms.txt. The full supplemental example combines those lemmas with the analytic orthonormal-kernel and affine-change argument. These formal results do not substitute for statistical coverage assumptions or experimental data checks.


## Final minor revision

See the [fresh core compiler and axiom transcript](editorial/Phase8v2-core-lean.txt). The declarations and the accepted paper statements for the three main theorems are the phase8-v1 versions. In the revised supplement, [ThreeAtom.exactWitness and ThreeAtom.intervalMinusPoint](research/ThreeAtom.lean) establish the algebraic moments, physical sites, positive weights and exact gap used in the four-reading construction. The upper bounds for the window and its points use the accompanying polynomial majorant and moment-matrix argument in the supplement. [Supplemental axiom output](research/three-atom-axioms.txt) · [Quadratic-field verification](research/check_interval.py)

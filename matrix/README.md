# Finite-band moment certificates

Run these commands from this directory using Python 3 with assertions enabled.

    python reproduce.py
    python check_multicenter.py

The first command checks the primal law, dual majorization on the whole continuous domain by rational Sturm arithmetic, and equality of the objective bounds for three supplied examples. The second regenerates multicenter_results.json, including exact fractions for the two-pair example, the predicted transition, its signed correction, and the finite-error optimum. It checks both interval moment blocks of the residual at the optimal anchor mass. All arithmetic in these two checks uses the standard library.

For independent algebraic decisions, install z3-solver (tested with distribution 5.4.1.0, engine 5.4.1).

    python reproduce.py --smt --output matrix_results.json
    python solve_bands.py example_union.json --bits 8 --witness

An input supplies a compact domain in the survival coordinate, targets as closed intervals (singletons have equal endpoints), and bands as triples of integer power, lower reading and upper reading. Write rational numbers as strings or integers. If times are commensurate, choose the largest common time unit before forming the powers and transform the domain and target in that unit. The feasible laws may use any number of atoms. Empty targets and empty reading lists are supported. The solver uses polynomial feasibility over the reals. Installed solvers can time out on large degrees. Such a failure returns an unresolved decision. The example including the infinite-rate endpoint has a compact attaining law. The manuscript explains the physical finite-rate attainment criterion.

The degree-five sparse-time example is checked directly by rational Sturm arithmetic. The SMT rerun independently solves the first two examples, one missing-power degree-three example, infeasible bands and empty-input boundary cases. PointGram.lean treats the rank-one threshold for a represented linear functional on a positive semidefinite symmetric bilinear space. The manuscript's multicluster expansion and extremal measure construction have analytic proofs.

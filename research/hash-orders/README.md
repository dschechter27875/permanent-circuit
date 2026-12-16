# The permanent over commutative rings

Research package for David Schechter, 15 December 2026. Work developed with AI assistance. This is a research draft for review. No priority claim is made.

## What to inspect

- The main result is in `proof/SharpRate.lean`, under `Permanent.ABP.bothFamilies`. It fixes the program and determinant families before choosing the ring, matrix or tolerance. The limiting exponent bound is 0.94451764025 plus any fixed positive epsilon. The eventual decimal base for ABP size and determinant dimension is 1.924545315.
- The first two pages of the PDF describe the new certificate. The source and the recorded rebuild are included. The Lean development encodes a program by an ordered list of instructions and its paths. Each instruction pays one vertex and two edge slots. Inspect BranchList.lean, BranchPaths.lean and DetFamily.lean for the precise model.
- The separate circuit theorem permanentFamily retains the earlier, looser decimal base 1.924555044. An old intermediate schedule checker also remains in the build. Its schedule.csv and batches.txt inputs are distinct from the new witness anchors.txt. Inspect the dependency report for the actual endpoint theorem.
- Pages 3 through 11 give written extensions. The new order list, explicit sufficient dimensions, arbitrary column weights, matching application and bit cost of graph construction have partial support only. Their end-to-end claims have not been formalized. The large explicit dimensions do not represent an observed speedup.
- No source here is a practical fast permanent evaluator. The sample evaluations exercise algebraic steps with toy parameters.

## Run the checks

From the unzipped package directory, run the standard-library tests alone with Python 3.

    sh run.sh --python

For the full build with an existing Lean 4.19.0 and pinned Mathlib cache, use

    sh run.sh

The latter checks for the package's own Mathlib cache and for the earlier Permanent_Checks_Compact installation under your Downloads folder. If it cannot locate either, first set up the pinned package. With Git, Python 3 and Elan installed, run the following in the package directory.

    cd proof
    elan toolchain install leanprover/lean4:v4.19.0
    lake env lean --version
    lake build Cache.Main
    lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import Mathlib[.]/ {print $2}' *.lean Analysis/*.lean Permanent/*.lean ../extra/*.lean | sort -u)
    cd ..
    sh run.sh

For the two extra files only, from a Lean 4.19.0 project with the necessary Mathlib cache, run lake env lean on the absolute paths to extra/ListCover.lean and extra/Occupancy.lean. These files do not depend on any local project module.

The recorded runs used Linux with a prepared Mathlib cache and a fresh temporary build of the project. The macOS bootstrap is supplied for convenience and has not been tested here. The additional kernel replay imports the certificate module as a dependency. It does not independently reproduce the native computation. Axiom inspection allows propext, Classical.choice, Quot.sound and one direct Lean.ofReduceBool dependency in Permanent.Exact.numeric. The witness can also be checked with Python using exact integer comparisons.

## Files

| Path | Purpose |
| --- | --- |
| proof/anchors.txt | Replacement witness with 272 rules, 31,460 spans and 5,411,120 checked endpoint inequalities |
| proof/audit_anchors.py | Exact integer replay. Run without Python's optimization flag. |
| proof/map.txt | One-based indices of retained rules in the starting witness, in new order |
| proof/data.txt | Fee numerator in billionths, rule count and span count |
| proof/replay_abp.py | Builds 120 project modules in a fresh directory |
| proof/audit/KernelReplay.lean | Replays project declarations reachable from the three main theorems outside the certificate import |
| proof/replay.log, audit.log and graph.log | Build, numerical and small-graph output respectively |
| extra/ListCover.lean | Greedy list under moment hypotheses, convex averaging and earliest choice |
| extra/Occupancy.lean | Geometric inverse, normalization, coefficient extraction and moment inversion |
| extra/check_cover.py | Exact small vertex enumeration and a greedy list with integer scores |
| extra/check_orders.py | Cellwise comparisons with a direct oracle. The oracle supplies thresholds and realized cells. |
| extra/check_occupancy.py | Weighted assignments and partial matchings checked against direct enumeration |
| extra/check_bounds.py | Rational checks of constants and exact power comparisons |
| search/ | Optional numerical search from the previous 326-rule book. This is independent of checking the proof. |

## Optional numerical search

A second run reproduced anchors.txt byte for byte from previous.txt. Its SHA-256 is 1afaf7c30991b3c9bb3bef971240bd4524f0b4f6513801ea12b1fea53eae08be. The verifier needs no optimizer. To try the search, run in a fresh writable copy of the unpacked directory.

    cd search
    OPENBLAS_NUM_THREADS=1 python3 reprice.py
    python3 generated/audit_anchors.py
    cmp generated/anchors.txt ../proof/anchors.txt

Use Python 3.12 with NumPy 2.3.5 and SciPy 1.17.0. The script uses the version-specific internal SciPy HiGHS interface for repeated linear programs. It does not overwrite an existing generated directory. Different LP solvers and floating-point behavior can give different multipliers. Every proposed certificate must pass an exact replay. The optimizer's objective value alone is insufficient.

The search reads previous.txt. It checks the starting rational prices, upper rounds to a scale of 10^16 and revisits the endpoint multipliers. The initial pass tries 0.944519. Each of ten passes estimates a boundary, aims two millionths below it to expose binding constraints, and keeps the revised multipliers. Trial targets may be infeasible. Only the serialized target 0.944517640 is asserted. SHA256SUMS covers the distributed files other than the checksum manifest itself.

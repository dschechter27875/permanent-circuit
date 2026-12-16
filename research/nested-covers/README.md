# Nested covers for the permanent

Research draft, 16 December 2026. The main certificate proves a system of numerical inequalities at D = 0.932750000. The 19-page accompanying proof explains why those inequalities imply a division-free ABP of size 2^(D n + o(n)) for the permanent over any commutative ring with identity. The strict outward base ceiling is 1.908911210512. This is an asymptotic size bound, with no estimate of practical speed or crossover. The new argument has not been formalized in Lean. No priority claim is made.

## Reproduce

Extract the archive and open Terminal in the extracted directory. The checks use only the Python standard library. They were tested with Python 3.12.16. Leave assertions enabled. On macOS run

```sh
shasum -a 256 -c SHA256SUMS
sh run.sh
```

On Linux use sha256sum instead of shasum -a 256. The global checkers parse the entire decompressed certificate. Run them sequentially if memory is limited. They can be quiet for several minutes. To check only the main numerical result, run

```sh
python3 -S verify.py global.xz
python3 -S replay.py global.xz
```

The last lines should report PASS global 932750000 and PASS global replay 932750000. Compare verify.log and replay.log. Their scales differ. Both must obtain nonnegative endpoint slacks and a strictly negative largest final coordinate. Neither uses an LP solver. Both read the same witness. The programs were written within the same research effort, so agreement is not independent peer review. Read pages 12–15 first for the new method. Pages 2–11 are needed for the full theorem.

## What is in the archive

- global.xz is the full UTF-8 JSON certificate compressed with xz. It has 378 rows (24 coarse, 317 rank, 2 moving, 5 promotion, 30 nested covers), 61,020 sweep endpoint tests and 73,674 price evaluations. Cover rows additionally check 86 branches each, including the insufficient-mass branch. Size 86 represents all sizes at least 86. No undocumented profile bucket assumptions enter the proof.
- The three top-level fields are the target in billionths, an ordered list of implications, and the final sparse multiplier vector. H prices a half-cut rule. R, M and P give the sweep records described on page 19. For A, the two-entry list is [u,q] in trillionths. The next field contains the 86 lists of earlier links and the weight for the current branch. A positive scale and an upper cap vector follow. Only two-entry A rules are used in the final witness. Longer legacy encodings in the checker are for earlier cover trials. The final result requires no intermediate certificate to be trusted.
- nlocal.py reads nested.json and checks W, the two extras and new.json in that order. Each is an 86-entry probability vector in trillionths. localpack.py derives the residual support in two ways. The two price engines handle the exact stationary point differently. baseaudit.py verifies the bases using adjacent rational numbers. These local rates are upper bounds for profile contributions, not full permanent algorithms at the local rates.
- checks.py reads diag0 through diag2 and local0 through local2, in W, first extra, second extra order. The first group is the typed chunk experiment. The second is conditional promotion. diagv.py and diagr.py implement independent price bounds. point.py calls the two promotion engines. stress.py reads stress.json with five later search profiles. Witnesses include plans, exact mesh endpoints and odds. These controls are separate from the global proof.
- algebra.py tests the hierarchy, merging and protected-column counts against small direct partition sums. It uses a direct final contraction on these small instances. star.py checks weighted multiway diagonal matching and a monotone moving boundary. These finite tests do not establish the asymptotics. The two general-purpose numerical proof checkers do not construct or audit an ABP implementation.
- The log files record successful checks. A numerical search log may list estimated scores and LP residuals. Those are proposal diagnostics only. No grid value is used as a theorem.

## Optional search

Search is separate from verification and uses NumPy 2.3.5 and SciPy 1.17.0 including private HiGHS bindings. Use a fresh copy. Scratch .bin files are Python pickles. Load only files generated locally by these commands. No pickles are shipped. Search paths depend on LP bases and time limits. The reproducible result is the final compressed certificate.

```sh
export OPENBLAS_NUM_THREADS=1
export OMP_NUM_THREADS=1
python3 nlocal.py generate
python3 chunkgen.py
python3 resume.py seed.xz bank
python3 lift.py bank 932500
python3 smallfit.py bank z932500 first
python3 rapid.py trial first
```

seed.xz is an earlier proposal menu with 158 rows. It is not a claimed global proof and is never read by run.sh. lift.py revalues its fixed links at the target in millionths. smallfit.py refits a subset. rapid.py bounds the search effort on individual LPs. dn.py tries active face directions and nested plans. hj.py separates over surviving branch hulls. The exact checkers, not floating-point WIN messages, decide whether the proposed inequalities suffice.

A saved trial can be extended by another search pass or by the support-function search. For example

```sh
python3 rapid.py left trial
python3 root.py right trial 80
python3 fuse.py joined trial left right
python3 rateup.py adjusted joined 932750
python3 root.py final adjusted 75
```

fuse.py requires an identical common prefix. rateup.py takes a stronger target bank and attempts to reuse it at a larger exponent with new cover capacities. retune.py searches an interval of integer millionths. To explore a new lower target from the actual witness, try

```sh
python3 resume.py global.xz old
python3 polish.py old 931000
python3 rapid.py exploratory q931000
```

A surviving point witnesses only the current relaxation. After a WIN export and check both proofs with sh checked.sh final, substituting the actual bank name. Keep the original global.xz intact. The saved JSON points can be verified without repeating the optimization.

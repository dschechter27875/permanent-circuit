# Reproducing the permanent proofs

Start with the [ABP supplement](Permanent_ABP.pdf) and [the combined theorem](SharpRate.lean). The [earlier circuit manuscript](Permanent_Circuit.pdf) supplies the decomposition and table counts. The [original circuit guide](README.md) documents the earlier proof.

## Using an existing cache

With Lean 4.19.0, the pinned Mathlib cache and Python 3 available, run these commands from the repository root.

```sh
cd proof
shasum -a 256 -c SHA256SUMS
python3 audit_anchors.py
python3 check_paths.py
sh verify_abp.sh
```

Use `sha256sum -c SHA256SUMS` on Linux. The driver can also use an existing Mathlib cache in the earlier Mac setup. Use `PROOF_JOBS=1 sh verify_abp.sh` to reduce concurrent memory use.

The compiler uses a fresh temporary directory. It rebuilds 107 shared modules, then checks the original family and audit and the remaining eleven modules. The expected last line is

```text
PASS. 120 local modules including permanentABP, permanentProjection and bothFamilies.
```

The Python certificate check covers 326 rules, 35,865 spans and 6,168,780 endpoint inequalities. The small graph test uses a fixed cutoff of one. It checks exact polynomial coefficients through dimension eight, signed matrices and all 512 binary matrices of dimension three. This illustrates the join. The Lean proof establishes the asymptotic bound.

## Fresh setup

From inside `proof/`, use Git, Python 3 and Elan. The initial download requires GitHub and Mathlib cache access. The cache command runs its Lean source to avoid a macOS issue with the compiled cache executable.

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake env lean --version
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import Mathlib[.]/ {print $2}' *.lean Analysis/*.lean Permanent/*.lean | sort -u)
sh verify_abp.sh
```

The recorded runs used a prepared Mathlib cache on Linux. The fresh network installation and macOS build have not been independently tested here.

## Additional kernel replay

Run `ABP_KERNEL_REPLAY=1 sh verify_abp.sh` from `proof/`. After the build, [KernelReplay.lean](audit/KernelReplay.lean) uses Lean's replay API on project declarations reachable from the three main theorems. The base environment includes the external libraries, TestBook and its imports. The recorded run resubmitted 1,737 declarations to the same Lean kernel. This leaves the native certificate in the trust boundary.

## Review from the statements back to the construction

| File | What to inspect |
| --- | --- |
| SharpRate.lean | Permanent.ABP.bothFamilies fixes both families before the ring, matrix and overhead tolerance. |
| BranchFamily.lean | Permanent.ABP.permanentABP connects the sum over paths to the permutation sum. It covers the empty matrix. |
| BranchList.lean and BranchPaths.lean | Inspect Code.ok, Program.valid, Program.size and Program.paths. The zero port means an absent edge, the one port means the source. Paths retain multiplicity. |
| DetFrame.lean and DetFamily.lean | Permanent.Projection.permanentProjection gives an explicit restricted symbol alphabet for a determinant of the stated dimension. |
| BranchCap.lean, BranchPrice.lean and BranchRate.lean | Per-class bounds with extra cost, the sublinear overhead estimate and exact integer comparison. |
| LinearEnd.lean and LinearLift.lean | Coefficient compilation, target extraction and summing all classes. |
| LinearLD.lean and LinearMoment.lean | Nilpotent iteration, triangular factors, integer constants and moments as actions on arbitrary input wires. |
| LinearJoin.lean and LinearDual.lean | Reversal including the shared right table across all masks, with the simultaneous pairing cost. |
| LinearBase.lean and LinearTable.lean | Restricted trace syntax and actual table transitions. |
| CheckedRun.lean, CertifiedPlan.lean, PermanentValue.lean | Underlying correctness and schedule guarantee reused from the circuit proof. |
| CombinedAudit.lean and BranchAudit.lean | Transitive axiom checks on the combined theorem and ABP theorem. |

The combined audit permits propext, Classical.choice, Quot.sound and Lean.ofReduceBool. It checks that the only direct call of Lean.ofReduceBool in the combined dependency graph occurs in Permanent.Exact.numeric._proof_1. That is the finite witness check in TestBook.lean. The decimal comparison in BranchRate.lean uses kernel reduction. Native evaluation still lies in the trust boundary. No independent external kernel replay or human referee review is claimed.

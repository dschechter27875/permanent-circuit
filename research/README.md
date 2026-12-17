# Verification guide

> **Research draft under verification.** The nested-cover checks establish numerical inequalities. The manuscript gives the argument connecting those inequalities to the ABP size bound. The Lean theorems below concern earlier constructions.

[Repository overview](../README.md) · [Nested covers](nested-covers/Mask_Covers.pdf) · [Hash orders](hash-orders/Permanent_Hash_Orders.pdf) · [Earlier and related results](notes/README.md)

Two separate calculations use different certificates. Each directory has its own inputs, source files, SHA-256 manifest and recorded output. Run the commands below from the repository root. Python 3.10 or newer suffices for the numerical checks. Keep assertions enabled. No optimizer or network connection is needed for those checks.

## 1. Nested covers

The [manuscript](nested-covers/Mask_Covers.pdf) proposes a division-free ABP with $2^{0.932750000n+o(n)}$ vertices plus edges. Taking a small prefix of ordinary blocks fixes a used-row set. Within cells of logarithmic size, a deterministic hierarchy of covering sets lets many such sets share the rest of the computation. Page 13 explains the unique choice of a chain. Page 14 counts surviving names, and page 15 locates the maximum over the continuous range of deferred mass.

To check the global numerical result alone, run

```sh
cd research/nested-covers
python3 -S verify.py global.xz
python3 -S replay.py global.xz
```

The two programs read the same compressed JSON witness. One uses repeated squaring to bound logarithms and the other uses a rational series. Their final lines should read `PASS global 932750000` and `PASS global replay 932750000`. The [verification log](nested-covers/verify.log) and [replay log](nested-covers/replay.log) record 378 implications, 61,020 sweep endpoint checks and 73,674 price evaluations. Each of the 30 nested-cover rules also checks 86 failure branches. See [witness format and optional search](nested-covers/README.md).

These checks establish the numerical inequalities. The proof that the stated costs suffice for computing the permanent, including the representation of masks, the join and the subexponential overhead, is written mathematics. Pages 16–18 discuss typed chunks and the limits of the tested alternatives.

## Profile results

Each row bounds the contribution of one particular block-size profile to the partition expansion. Only the global certificate covers every profile.

| Input | Previous or control calculation | Nested-cover exponent ceiling |
| --- | ---: | ---: |
| [W](nested-covers/plusw93896.json) | 0.935802890431 (earlier draft) | 0.850290853992 |
| [First extra profile](nested-covers/extra.json) | 0.935595424796 (promotion) | 0.851045840262 |
| [Second extra profile](nested-covers/extra.json) | 0.935312497308 (promotion) | 0.850549144251 |
| [Earlier test profile](nested-covers/new.json) | — | 0.842435303878 |

[Inputs](nested-covers/nested.json) · [Local checks](nested-covers/nlocal.py) · [Local output](nested-covers/nested.log) · [Chunk and promotion controls](nested-covers/controls.log) · [Additional profiles](nested-covers/stress.log)

## 2. Repriced two-table proof in Lean

The [combined theorem](hash-orders/proof/SharpRate.lean) gives one ABP family and one determinant family fixed before the ring and matrix. It proves correctness for every dimension and the bounds for sufficiently large dimensions. With any fixed positive $\varepsilon$, the exponent is at most $0.94451764025+\varepsilon$ eventually. The theorem separately proves the decimal bound $1.924545315^n$.

| Inspect | Where |
| --- | --- |
| Program size, paths and allowed labels | [BranchList](hash-orders/proof/BranchList.lean) · [BranchPaths](hash-orders/proof/BranchPaths.lean) |
| ABP and determinant statements | [BranchFamily](hash-orders/proof/BranchFamily.lean) · [DetFamily](hash-orders/proof/DetFamily.lean) |
| Decimal comparison and the finite witness | [BranchRate](hash-orders/proof/BranchRate.lean) · [TestBook](hash-orders/proof/TestBook.lean) |
| 272 rules, 31,460 spans and 5,411,120 endpoint inequalities | [Independent Python checker](hash-orders/proof/audit_anchors.py) · [Output](hash-orders/proof/audit.log) |
| Native evaluation and kernel replay | [Dependency audit](hash-orders/proof/CombinedAudit.lean) · [Replay code](hash-orders/proof/audit/KernelReplay.lean) · [Build log](hash-orders/proof/replay.log) |

For the complete set of Python checks for the two main drafts, run `sh research/check.sh`. For the 120-module Lean build, follow the [setup instructions](hash-orders/README.md#run-the-checks) with Lean 4.19.0 and the pinned Mathlib revision, then run `sh research/hash-orders/run.sh`. The kernel replay covers 1,737 declarations outside the finite certificate module. The finite check uses native evaluation. The Python checker provides a separate calculation of its inequalities.

Pages 3–11 of the [hash-orders note](hash-orders/Permanent_Hash_Orders.pdf) include separate row-order, threshold, weighted assignment and construction-time arguments. [ListCover](hash-orders/extra/ListCover.lean) and [Occupancy](hash-orders/extra/Occupancy.lean) prove supporting lemmas. The combined theorem does not certify these extensions.

## 3. Original revision

The [original ABP package](../proof/README_ABP.md) uses 326 rules and gives the earlier $1.924555043^n$ bound. Its circuit proof remains available. Keep the two Lean projects in their respective directories because they use the same module names with different constants and witnesses.

For compatibility with case-insensitive filesystems, the supporting [Lean log](hash-orders/extra/Occupancy-lean.log) and [Python log](hash-orders/extra/occupancy.log) have distinct filenames here. Only the Lean log path changed in the hash-orders manifest.

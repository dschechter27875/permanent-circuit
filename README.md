# Branching programs for the permanent

**David Schechter** · Research drafts for review · 16 December 2026

[Latest manuscript](research/nested-covers/Mask_Covers.pdf) · [Lean theorem](research/hash-orders/proof/SharpRate.lean) · [Verification guide](research/README.md) · [Research notes](research/notes/README.md)

For an $n$ by $n$ matrix, the permanent sums the products obtained by choosing one entry from every row and every column. This project studies how small a division-free algebraic branching program (ABP) can be when the **same graph works over every commutative ring with identity**. For each $n$, the graph is fixed before the ring and input matrix are chosen. Edges carry $1$, $-1$ or an input entry.

## Results and evidence

| Construction | Asymptotic bound | What has been checked |
| --- | --- | --- |
| [Nested covers](research/nested-covers/Mask_Covers.pdf), ABP vertices plus edges | $2^{0.932750000n+o(n)}$, hence $O(1.908911210512^n)$ | Written proof. Two exact-arithmetic programs check the global numerical certificate. The reduction to an ABP remains outside Lean. |
| [Repriced two-table construction](research/hash-orders/Permanent_Hash_Orders.pdf), ABP size and determinant dimension | Each eventually at most $1.924545315^n$ | Lean 4.19.0 theorem [Permanent.ABP.bothFamilies](research/hash-orders/proof/SharpRate.lean) and an [integer check](research/hash-orders/proof/audit_anchors.py) of the witness |
| [Original circuit](proof/Permanent_Circuit.pdf), binary arithmetic gates | Eventually at most $1.924555044^n$ | Lean theorem [permanentFamily](proof/Family.lean) |

The numbers measure size. They give no practical crossover. The nested-cover bound applies to the ABP. The determinant theorem in Lean uses the repriced two-table bound. The [hash-order extensions](research/hash-orders/Permanent_Hash_Orders.pdf) on pages 3–11 have separate written arguments with partial formal checks.

## What changed

A table usually has to remember which rows have already been used. The nested-cover construction groups many possible used-row sets inside a larger set. It processes the newly included rows and then discards the earlier set's identity. A deterministic choice of covers gives each term one route through the graph.

Read **pages 12–15** of [Nested covers for the permanent](research/nested-covers/Mask_Covers.pdf) for the construction, the count of remaining states and the continuous maximum. Pages 2–11 explain the other rules used to cover all profiles. Page 19 describes the certificate. The [profile results](research/README.md#profile-results) concern individual pieces of the sum.

## Reproduce the checks

Run these commands from the repository root with Python 3.10 or newer and assertions enabled. The numerical checks use the standard library.

```sh
sh research/check.sh
```

For the Lean rebuild, follow the [pinned Mathlib setup](research/hash-orders/README.md#run-the-checks), then run the following from the repository root.

```sh
sh research/hash-orders/run.sh
```

The [Lean dependency audit](research/hash-orders/proof/CombinedAudit.lean) identifies one direct use of `Lean.ofReduceBool` in [the finite certificate check](research/hash-orders/proof/TestBook.lean). The [kernel replay](research/hash-orders/proof/replay.log) retains that native-evaluation assumption.

## Earlier work

The [original proof directory](proof/README_ABP.md) preserves the 326-rule construction and its [ABP supplement](proof/Permanent_ABP.pdf). The [research index](research/notes/README.md) covers the intervening bounds, restricted width lower bounds, sparse-plus-low-rank matrices, modular results and three-table joins.

OpenAI models assisted with this research and formalization. These drafts make no priority claim. Independent scrutiny of the mathematical arguments is welcome.

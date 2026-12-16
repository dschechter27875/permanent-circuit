# Circuits and branching programs for the permanent

**David Schechter** · Research draft for independent review · 16 December 2026

### [Manuscript in progress · Nested covers for the permanent (PDF)](research/nested-covers/Mask_Covers.pdf)

[Hash orders (PDF)](research/hash-orders/Permanent_Hash_Orders.pdf) · [ABP supplement (PDF)](proof/Permanent_ABP.pdf) · [Original circuit paper (PDF)](proof/Permanent_Circuit.pdf) · [Lean theorem](research/hash-orders/proof/SharpRate.lean) · [Reproduce the checks](research/README.md)

The current draft proposes an $O(1.908911210512^n)$ size bound for computing the permanent by **division-free arithmetic circuits and algebraic branching programs (ABPs)**. For each dimension, the same construction works over every commutative ring with identity.

## Results

| Construction | Size bound | Verification |
| --- | --- | --- |
| [Nested covers](research/nested-covers/Mask_Covers.pdf) · ABP and resulting circuit | $O(1.908911210512^n)$ | Written proof and [two exact numerical checks](research/README.md). The full construction remains outside Lean. |
| [Repriced two-table construction](research/hash-orders/Permanent_Hash_Orders.pdf) · ABP size and determinant dimension | Each eventually at most $1.924545315^n$ | Lean 4.19.0 · [bothFamilies](research/hash-orders/proof/SharpRate.lean) |
| [Original circuit construction](proof/Permanent_Circuit.pdf) · binary arithmetic gates | Eventually at most $1.924555044^n$ | Lean 4.19.0 · [permanentFamily](proof/Family.lean) |

### Why the circuit gets the same bound

The manuscript bounds the ABP's vertices plus edges by $2^{0.932750000n+o(n)}$. To obtain a circuit, set the source value to one and process the vertices in topological order. For each incoming edge, multiply its predecessor's value by its label and add the result to the running sum. A label of $-1$ uses subtraction. Each edge therefore costs at most two binary gates. The sink gives the permanent, and the constant factor preserves the exponential base.

These are asymptotic size bounds. No practical crossover is claimed. Pages 3–11 of the hash-orders paper give separate extensions with partial formal checks.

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

# Circuits and branching programs for the permanent

**David Schechter** · 16 December 2026

> **Research draft under verification** · This work has not been peer reviewed. Two Python programs check the numerical certificate for the proposed nested-cover bound. The full argument appears in the manuscript. The Lean proofs cover earlier constructions only.

### [Manuscript in progress · Nested covers for the permanent (PDF)](research/nested-covers/Mask_Covers.pdf)

[Verification guide](research/README.md) · [Hash orders (PDF)](research/hash-orders/Permanent_Hash_Orders.pdf) · [ABP supplement (PDF)](proof/Permanent_ABP.pdf) · [Original circuit paper (PDF)](proof/Permanent_Circuit.pdf) · [Research notes](research/notes/README.md)

This project studies how much computation different row partitions can share when computing the permanent. For each matrix dimension, the proposed division-free algebraic branching program (ABP) uses the same graph over every commutative ring with identity. Its edges carry $1$, $-1$ or a matrix entry.

## Results and verification status

| Construction | Asymptotic size | Evidence |
| --- | --- | --- |
| [Nested covers](research/nested-covers/Mask_Covers.pdf) · ABP and resulting circuit | Proposed $O(1.908911210512^n)$ | [Two numerical checks](research/README.md#1-nested-covers) and a written argument. The full theorem has not been formalized in Lean. |
| [Repriced two-table construction](research/hash-orders/Permanent_Hash_Orders.pdf) · ABP size and determinant dimension | Each eventually at most $1.924545315^n$ | Lean 4.19.0 theorem [bothFamilies](research/hash-orders/proof/SharpRate.lean) |
| [Original circuit construction](proof/Permanent_Circuit.pdf) · binary arithmetic gates | Eventually at most $1.924555044^n$ | Lean 4.19.0 theorem [permanentFamily](proof/Family.lean) |

These bounds concern asymptotic size. They give no practical crossover estimate. The [verification guide](research/README.md) explains the native evaluation assumption in the Lean certificate check and the scope of the separate extensions.

## How the construction works

A table usually has to remember which rows have already been used. Nested covers group many possible used-row sets inside a larger set. Once the program processes the newly included rows, it can discard the earlier set's identity. A deterministic choice of covers gives each term one route through the graph.

Pages 12–15 of the [manuscript](research/nested-covers/Mask_Covers.pdf) describe the construction and bound the number of states. Pages 2–11 give the other rules used to cover all profiles. Page 19 describes the certificate. The [profile results](research/README.md#profile-results) concern individual contributions to the sum.

### Why the circuit gets the same bound

The manuscript proposes a bound of $2^{0.932750000n+o(n)}$ on the sum of the ABP's vertices and edges. To obtain a circuit, set the source value to one and process the vertices in topological order. For each incoming edge, multiply its predecessor's value by the edge label and add the result to the running sum. Each edge costs at most two binary gates, so the exponential base is unchanged.

## Reproduce the checks

Run the numerical checks from the repository root with Python 3.10 or newer and assertions enabled.

```sh
sh research/check.sh
```

For the earlier Lean results, follow the [pinned Mathlib setup](research/hash-orders/README.md#run-the-checks), then run

```sh
sh research/hash-orders/run.sh
```

The [Lean dependency audit](research/hash-orders/proof/CombinedAudit.lean) identifies one direct use of `Lean.ofReduceBool` in [the finite certificate check](research/hash-orders/proof/TestBook.lean). The [kernel replay](research/hash-orders/proof/replay.log) retains that native-evaluation assumption. The [original proof directory](proof/README_ABP.md) preserves the earlier 326-rule construction.

## Related work and AI assistance

The project builds on Radu Curticapean's [Get Permanent Results Faster by Counting Stars](https://arxiv.org/abs/2611.03636). Related work includes [Curticapean's subsequent constructions](https://github.com/counthom/algebraic-complexity) and [the three-block approach of Yao, Wang and Liu](https://github.com/zeph1912/algorithm_permanent_ring). This repository makes no claim of priority or of a best-known bound.

OpenAI models assisted with the research, writing, code and Lean formalization. Independent review of the mathematical arguments and verification scripts is welcome.

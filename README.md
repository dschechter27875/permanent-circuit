# Branching programs for the permanent

**David Schechter · Research draft for independent review**

[Five-page ABP supplement](proof/Permanent_ABP.pdf) · [Companion circuit paper](proof/Permanent_Circuit.pdf) · [Combined Lean theorem](proof/SharpRate.lean) · [Reproduce the checks](proof/README_ABP.md)

For each dimension $n$, the same algebraic branching program computes the permanent over every commutative ring with identity. The program is fixed before the ring and the input matrix are chosen. The proof also gives a determinant representation with the same asymptotic bound.

| Construction | What the bound counts | Eventual upper bound | Lean theorem |
| --- | --- | --- | --- |
| Algebraic branching program (ABP) | Vertices plus edges | $1.924555043^n$ | [permanentABP](proof/BranchFamily.lean) |
| Determinant representation | Matrix dimension | $1.924555043^n$ | [permanentProjection](proof/DetFamily.lean) |
| Original division-free circuit | Binary arithmetic gates | $1.924555044^n$ | [permanentFamily](proof/Family.lean) |

The ABP uses edge labels $1$, $-1$ and input entries. The determinant matrix also permits zero. The [joint theorem](proof/SharpRate.lean) bounds both new quantities by $2^{(0.94452493325+\varepsilon)n}$ for every fixed positive $\varepsilon$ and all sufficiently large $n$.

## How the ABP proof works

The companion circuit pairs many outputs of two shared tables. The ABP proof [reverses the entire right computation](proof/LinearDual.lean) once, so all pairs can use the same table. A [finite linear recurrence](proof/LinearLD.lean) implements the triangular factors. The [path-sum proof](proof/BranchPaths.lean) connects the resulting graph to the permanent. The [determinant construction](proof/DetFrame.lean) uses two extra rows and columns per linear step.

The supplement addresses the ABP size question left open in the earlier manuscript. Both papers remain available as LaTeX sources for the [supplement](proof/Permanent_ABP.tex) and [companion](proof/Permanent_Circuit.tex).

## Scope and verification

Correctness holds for every dimension. The bounds are asymptotic. One width estimate in this proof requires $n > 2^{10^{138}}$. This gives no practical crossover. The formal results concern size. Page 5 of the supplement gives a separate written argument about generating the wiring.

The Lean 4.19.0 replay includes 120 project modules. The [dependency audit](proof/CombinedAudit.lean) locates a single direct use of `Lean.ofReduceBool` in the [finite certificate check](proof/TestBook.lean). That step relies on native evaluation. The independent Python checker uses integer arithmetic.

Run the following from the repository root with the pinned Mathlib cache available. See the [setup instructions](proof/README_ABP.md) for a fresh checkout.

```sh
cd proof
shasum -a 256 -c SHA256SUMS
python3 audit_anchors.py
python3 check_paths.py
sh verify_abp.sh
```

[Lean replay](proof/results/lean-replay.txt) · [Additional kernel replay](proof/results/kernel-replay.txt) · [Numerical checker](proof/anchor-output.txt) · [Small graph tests](proof/results/check-paths.txt)

The research and formalization were developed with assistance from OpenAI models. This draft makes no priority claim.

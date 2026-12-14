# A two-table circuit for the permanent

**David Schechter · Research draft for independent review**

This repository contains a Lean 4 proof and a separate Python checker for an arithmetic circuit upper bound for the permanent. The research and formalization were developed with assistance from OpenAI models.

[Read the mathematical argument](proof/Permanent_Circuit.pdf) · [Final Lean theorem](proof/Family.lean) · [Reproduction instructions](proof/README.md#fresh-setup-without-the-earlier-project)

## Result

For each dimension $n$, a single division-free circuit computes the permanent of every $n$ by $n$ matrix over every commutative ring with identity. For sufficiently large $n$, its size is at most $1.924555044^n$, which gives an $O(1.92456^n)$ bound. Size counts binary additions, subtractions and multiplications. The circuit may reuse wires. Only matrix entries and the constants zero and one are free inputs.

The formal theorem concerns circuit size. Page 8 gives a separate written argument about the time to generate the wiring. The formalization makes no claim about bit complexity, practical speedups, or priority.

## How to review the proof

- [CircuitList.lean](proof/CircuitList.lean) defines the gates, permissible references, evaluation and cost.
- [UniversalCircuit.lean](proof/UniversalCircuit.lean) chooses a single circuit before the ring and matrix are supplied.
- [Family.lean](proof/Family.lean) gives the final statement, including the permutation sum and asymptotic bound.
- [TestBook.lean](proof/TestBook.lean) checks the numerical witness using native evaluation. [TrustAudit.lean](proof/TrustAudit.lean) inspects the theorem dependencies.
- [audit_anchors.py](proof/audit_anchors.py) checks the same certificate separately using Python integers.

## Reproduce the checks

From the repository root, verify the inputs and run the numerical checker with Python 3.

```sh
cd proof
shasum -a 256 -c SHA256SUMS
python3 audit_anchors.py
```

For Lean 4.19.0, start with the [fresh setup instructions](proof/README.md#fresh-setup-without-the-earlier-project) from inside the `proof` directory. With the pinned Mathlib cache available, run `sh verify.sh` there. Paths in the earlier Mac walkthrough refer to the standalone archive. In this repository the same files are under `proof/`.

## Verification and trust

The recorded Linux replay rebuilt 99 local modules, then checked the family theorem and its dependencies. The final proof uses `propext`, `Classical.choice`, `Quot.sound` and `Lean.ofReduceBool`. The last dependency is used to accept the numerical certificate and requires trust in Lean's native evaluation.

[Lean build log](proof/replay-99.txt) · [Theorem and axiom report](proof/replay-family.txt) · [Python output](proof/anchor-output.txt)

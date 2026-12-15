# A two-table circuit for the permanent

The [ABP supplement](Permanent_ABP.pdf) extends this result. The [complete replay instructions](README_ABP.md) cover the branching program and determinant proofs as well as the original circuit.

Start with Permanent_Circuit.pdf. Page 7 explains the quantifiers. Page 8 is a separate written argument. Appendices A and B explain the numerical certificate and the estimates for all prefixes.

## Replay on the previously prepared Mac

Unzip PermanentCircuit.zip into Downloads. Keep the existing Mathlib cache. The new folder includes all local proof sources and data. No older add-on folder is required.

```sh
cd "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive"
sh "$HOME/Downloads/PermanentCircuit/verify.sh"
```

The replay compiles 99 local modules from source, then checks Family.lean and TrustAudit.lean. Some steps, especially the numerical check TestBook, can take several minutes. The order can vary. Wait for the final line.

```text
PASS. Permanent.Gates.permanentFamily and dependency audit.
```

If memory is limited, replace the second command with

```sh
PROOF_JOBS=1 sh "$HOME/Downloads/PermanentCircuit/verify.sh"
```

Optional checks from the unzipped folder use only standard macOS utilities and Python 3.

```sh
cd "$HOME/Downloads/PermanentCircuit"
shasum -a 256 -c SHA256SUMS
python3 audit_anchors.py
```

The second command verifies file integrity. The third independently reimplements the certificate tests with integer arithmetic. Its output is in anchor-output.txt. It does not certify the algorithm by itself.

## What the proof says

**Permanent.Gates.permanentFamily** is the final theorem. For each natural number n, one fixed, division-free arithmetic circuit computes the permutation sum for every n by n matrix over every commutative ring with identity. For all sufficiently large n its number of binary gates is at most (1924555044 / 1000000000)^n. The theorem also proves the advertised O(1.92456^n) gate count using Mathlib's asymptotics. It includes n = 0 in the correctness statement. For sizes below the threshold the construction may use the defining sum.

**Permanent.Gates.universalCircuit** states the exact eventual bound using Matrix.permanent. The circuit is quantified before the ring and the matrix. No decomposition, selected schedule, cost hypothesis, or certificate assumption is a premise.

### Review the proof starting from the end

1. Read CircuitList.lean. Code is a finite sequence built by appending binary gates. A Port is zero, one, an entry or an earlier gate. Circuit.valid checks both inputs to each gate and the final output reference. Code.size counts one per emitted gate. Inspect Op.eval, Port.get, Code.store and Circuit.eval. Free copying permits shared subcomputations.
2. Read UniversalCircuit.lean and Family.lean. The intermediate theorem gateBound concerns individual evaluations. Choosing a symbolic matrix in an iterated polynomial ring gives a single circuit for all specializations. Map preservation is proved for every gate. The last theorem spells out the finite sum directly.
3. GateEnd.lean and CheckedRun.lean connect the exact output, charged computation and measured size. GateTrace.lean through GateClass.lean pay for binary operations and sharing. MarkerBox.lean and MarkerOps.lean describe the retained coefficients. ExplicitLDL.lean and ExplicitJoin.lean give concrete factors over a truncated ring.
4. PermanentValue.lean proves expandedSum equals Matrix.permanent. FiberIndex, TaskIndex, PlanIndex, ReverseIndex, ForwardIndex, TermIndex and SourceWeight account for the two directions of the bijection and the weights. The partition identity itself is in Analysis/Expansion.lean.
5. LedgerPlan.lean gives verifiedBudget. CertifiedPlan.lean applies the finite witness in TestBook.lean. WitnessArith.lean defines the test. The other Witness modules prove its consequences for the real inequalities. RankCheck.lean and PrefixCheck.lean cover ordering and partial visits. SearchBudget.lean gives a related guarantee for minimizing orders.

## Scope and trust

The arithmetic circuit theorem is a formal proof of existence in the stated model. It does not provide an executable gate generator with a Lean-verified construction time. It does not bound bit complexity for arbitrary encoded coefficients, memory traffic, or elapsed time. The proof does not compare practical implementations, resolve the sparse-plus-low-rank or restricted lower-bound questions, or establish originality.

The two replay logs are from Linux with Lean 4.19.0 and the existing Mathlib cache. The first log is the fresh 99-module rebuild. The second runs the last module again against those freshly built dependencies and checks the family theorem and audit. The supplied script performs the same two stages in one temporary build directory without repeating UniversalCircuit. No macOS run of this new release is claimed.

The axiom audit for permanentFamily reports propext, Classical.choice, Quot.sound and Lean.ofReduceBool. The last one occurs directly in the proof of Permanent.Exact.accept Permanent.Exact.witness = true. It trusts native evaluation. The replay reports the dependency and rejects any axiom outside that set. Some older imported lemmas also use native evaluation, but their proofs are outside the final theorem's dependency chain. The archive carries the exact anchors.txt consumed by the checker and the data needed to rebuild earlier imports. No proof placeholders are needed.

## Fresh setup without the earlier project

Use a machine with Elan, Git and Python 3. The package pins Lean 4.19.0 and Mathlib v4.19.0. From the unzipped folder, with network access to GitHub and the Mathlib cache, run

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake env lean --version
lake build Cache.Main
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get $(awk '/^import Mathlib[.]/ {print $2}' Analysis/*.lean | sort -u)
sh verify.sh
```

The source interpreter command avoids running the compiled cache executable on Macs with a dyld issue. The fresh network installation path was not tested in this environment. The verified build used the project's existing cached dependencies. The temporary compiler directory contains only the newly generated local objects. The fresh replay expects the pinned Mathlib release.

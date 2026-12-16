# Permanent research checks

Research draft for David Schechter, 15 December 2026.

Start with Permanent_Modular_Circuits.pdf. The proposed sub-1.88 modular bound requires that the displayed modulus annihilate the ring. The result on consecutive sizes over arbitrary rings concerns a partial sum in the Binet–Minc expansion. Neither result is an unrestricted sub-1.88 permanent algorithm.

Permanent_Three_Tables.pdf gives two further reductions. Pages 6–9 use an external geometric price theorem for the lower bound on arbitrary trilinear inputs. The other reduction and the modular paper do not rely on this theorem. The estimate near 1.87972 in the three-table note is a lower estimate on a generic contraction, never an algorithmic upper bound.

## Replay

From this extracted directory on macOS, run the commands below with Python 3.10 or newer. Keep assertions enabled. All scripts use only the standard library. On Linux use sha256sum instead of shasum -a 256.

    shasum -a 256 -c SHA256SUMS
    python3 profiles.py
    python3 second.py
    python3 periodic.py
    python3 prices.py
    python3 geometry.py
    python3 six.py
    python3 triples.py
    python3 interpolate.py

Matching logs are included. Each script stops on failure. The seconds required depend on the machine. The coefficient and second interval checks are the slowest. The cases are finite tests of the indicated steps. They do not generate a large permanent circuit, prove the selection argument, or establish the formal asymptotic bound.

* profiles.py checks the two profile bounds and the four modular width estimates. A floating point guess proposes each rational price. All proof inequalities use exact rational bounds. It estimates logs via the series for twice the inverse hyperbolic tangent with a rational tail bound. It uses midpoint tangents and secants, with a valuation cutoff of 1024.
* second.py verifies the modular inequalities again with a cutoff of 2048, an endpoint grid, outward integer rounding, different power bounds and integer power log comparisons. It also compares a partial expansion with direct permutations on 32 integer examples. It shares the elementary partition generator from triples.py for these examples. Only four partition occurrences are skipped in that small modular sample.
* periodic.py checks the new estimates for sizes 7, 8 and 9 and examples of the moving cut. It does not execute the whole triangular join.
* prices.py verifies the five-rule certificate, including the tail endpoints. geometry.py verifies a polygon and trigonometric inequalities. six.py verifies the weighted votes exactly. profile.json stores the 86 row masses in units of 10^-12 from the earlier rate-limits example, with the final coordinate treated as size 86.
* triples.py checks the algebraic three-table reconstruction on 64 matrices with direct joins and arbitrary fixed routes. It includes examples in even characteristic. interpolate.py checks all retained coefficients in its 72 examples against direct expansions with the stated cyclotomic extension.

## Lean 4.19.0

Run from this folder using an existing project with mathlib v4.19.0 installed. The example below uses David's earlier project path. Adjust only that path if needed.

    checks="$PWD"
    cd "$HOME/Downloads/Permanent_Checks_Compact/Permanent_Adaptive"
    lake env lean -j2 -DwarningAsError=true "$checks/Regional.lean"

The file is standalone apart from Mathlib. Compare the axiom report with lean.log. There are thirteen local lemmas. Six prove the residue charge conditions for moduli eight and nine, three give the abstract valuation estimate and divisibility implications, and four concern mixtures, tails, regrouping and a norm identity. The Lean file does not import or verify the Python certificates. In particular the generic divisibility hypothesis must be supplied by the written argument. It contains no proof of the end-to-end runtime.

## Sources

The two TeX sources are included. They can be compiled with a TeX Live installation with the listed packages, using pdflatex twice for each source. The work is for review. No external code or earlier large Lean repository is required for the Python replay.

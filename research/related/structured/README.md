# Permanents of sparse matrices plus a factored term

Sparse_Plus_Rank.pdf is a three-page proposed extension of the sparse-permanent argument in Ryan O'Donnell's exposition. Its proof and references are in Sparse_Plus_Rank.tex. Compile with pdflatex. This draft has no Lean proof and makes no priority claim. It assumes the pattern and factors are supplied.

Run python3 check.py using Python 3.10 or later with assertions enabled. No dependencies are required. The expected output is in checks.log.

The first test checks the integrality and values of the parity interpolant on 2,924 intervals through dimension 24. The other tests exercise the structured submatrix and reconstruction calculations for a three-bit cube, using 3, 4 and 5 rows. On the central weights 1 and 2 the interpolant is minus the sum of the three sign variables. The correction connects words at odd distance and factors through two parity classes. Row words are distinct, column words their complements, the sparse pattern diagonal, and the supplied extra term has width one. Every run uses the same seeded inputs over the integers and four residue rings. Hermite reconstruction uses two coefficients at each of three nodes in the algebra defined by the 35th cyclotomic polynomial. The program compares the answer against direct permutation expansion. It includes moduli where 2, 5 or 7 fail to be units.

The tests are deliberately small checks of the identities. They do not implement the general labeling, Smith form, asymptotic parameter choices or a fast unrestricted permanent algorithm. Neither the examples nor the earlier, separate Lean project verify this proposed theorem.

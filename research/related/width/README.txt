A width lower bound for permanent tables
David Schechter, December 14, 2026

Compile the note twice with pdfLaTeX and the standard TeX Live recommended fonts.

Run both numerical checks in this directory with Python 3.10 or later, with assertions enabled.

python3 saddle.py
python3 other_cases.py

The included logs give the expected output. The scripts use the Python standard library and require no external files. They check the interval and rational estimates used in the proof. They do not verify the combinatorial reductions or any general running-time bound.

The integral abelianizations and completed homology at three

Use the same scratch directory, tower-input.txt, and stage data as the parent
verification. Copy the files in this directory into scratch. Uncompress
ternary-input.txt.gz and ab-mixed-input.txt.gz. To regenerate both files from
matrices, copy ../../adic27.g to scratch and run python3 local-input.py
with NumPy available. Run this after chain.m, using covers.py and matrices.txt
from the parent verification.

Compile and run these three systems. All tests use genuine lifted relations.
  c++ -O3 -std=c++17 -DMIXED=0 ab-three.cpp -o ab0
  c++ -O3 -std=c++17 -DMIXED=1 ab-three.cpp -o ab1
  c++ -O3 -std=c++17 -DMIXED=1 power.cpp -o power1
  ./ab0 1800
  ./ab1 1800
  ./power1 1800
  python3 verify-three-ranks.py
The last command performs independent elimination over F3 using ordinary
Python. Magma also verifies that the 28 known solutions annihilate every
equation and have the asserted dimension. For example, run
  magma -b input:=power-mixed-rows.txt ab-rank.m
The first 28 rows of each file are the known sections. The subsequent rows
are the linear conditions on the central coordinates. In the abelian test
the central parameters include the cubes of basis lifts. In the powerfulness
test they include the alternating commutators instead. The latter excludes
a nonabelian class-two exponent-three quotient.

For the exponent-two assertion, first regenerate rows-5.txt and rows-6.txt
as in the parent instructions. Then run
  magma -b job:=5 bockstein.m
  magma -b job:=6 bockstein.m
Both augmented binary matrices gain two independent columns.

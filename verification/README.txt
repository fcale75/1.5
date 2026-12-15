Verifying the Hurwitz modular group presentation
===============================================

From this directory, use a C++17 compiler with assertions enabled.

    c++ -std=c++17 -O2 verify-geometry.cpp -o /tmp/hurwitz-geometry
    /tmp/hurwitz-geometry

The output should agree with geometry-results.txt. The program checks the
complete list of edge orbits through level four, both unit-neighbor tests,
the three unit triangle orbits, the two tetrahedra and the generator formulas.
It needs no external data. If supported by the compiler, adding
-fsanitize=signed-integer-overflow -fno-sanitize-recover=all checks for
arithmetic overflow during the run. These options were used for the saved
results.

For the horoball cover in Appendix A and the spherical caps in Section 5:

    c++ -std=c++17 -O2 verify-cover.cpp -o /tmp/hurwitz-cover
    /tmp/hurwitz-cover
    c++ -std=c++17 -O2 verify-caps.cpp -o /tmp/hurwitz-caps
    /tmp/hurwitz-caps

The first verifies the strict covering inequality on 73,976 boxes. The
second gives the number of endpoint pairs, the number of nonempty
polytopes and the exact largest squared radius in each entry of the
table in Section 5. The two programs use integer arithmetic. The caps
program uses a compiler with 128-bit integer support (Clang or GCC).

For the independent check of the historical presentation, obtain the authors'
repository at commit b3e23241940f2f79da281463e09a0ed10320b21b:

    git clone https://github.com/alice-mark/LatticePresentations.git
    git -C LatticePresentations checkout b3e23241940f2f79da281463e09a0ed10320b21b
    c++ -std=c++17 -O2 verify-source.cpp -o /tmp/hurwitz-source
    /tmp/hurwitz-source LatticePresentations/quaternions/magma

This checks the full lists of numbered equations in mondo1.m through mondo10.m
and evaluates every distinct number as a projective quaternionic matrix
identity. The expected output is in source-results.txt.

For the group presentations, start Magma in the directory containing hurwitz.m
and hurwitz-two-generator.m and enter the following commands, in order.

    load "hurwitz.m";
    Ngens(G); #Relations(G); AbelianQuotientInvariants(G);
    load "hurwitz-two-generator.m";
    Ngens(G); #Relations(G); AbelianQuotientInvariants(G);

The two lines of invariants give 13, 75, [ 3 ] and 2, 70, [ 3 ].

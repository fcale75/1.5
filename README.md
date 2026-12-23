# 1.5

Computations accompanying the paper *The abelian congruence subgroup property* (F. Calegari), on lattices in groups of rank 1½, such as Sp(n,1).

The paths below are the ones cited in the paper.

## Section 2: the Hurwitz modular group

| Path | What it is |
|---|---|
| `hurwitz.m` | Magma: the presentation of the Hurwitz modular group with 13 generators and 75 relations (Theorem 2.2 of the paper). |
| `hurwitz-two-generator.m` | Magma: the presentation on the two generators A, B with 74 relations. |
| `verification/` | C++ programs (integer arithmetic only) proving the finite statements used for the presentation; see `verification/README.txt`. |
| `verification/verify-geometry.cpp` | The common-neighbour lemma (29,951 configurations), the three orbits of unit triangles, the two tetrahedra, and the generator identities. Expected output: `geometry-results.txt`. |
| `verification/verify-cover.cpp` | An independent check of the horoball covering theorem of Mark and Paupert at height 229/256. |
| `verification/verify-source.cpp` | Checks that the relations of the presentation of Mark and Paupert hold for the matrices (needs their repository; see the README there). |
| `homology/odd-torsion/verification/principal-three/` | The computation of H^1 of the principal congruence subgroup of level 3 with coefficients in F_2 (dimension 28); see the README there. |

To run the two main checks:

    c++ -std=c++17 -O2 verification/verify-geometry.cpp -o /tmp/hurwitz-geometry && /tmp/hurwitz-geometry
    c++ -std=c++17 -O2 verification/verify-cover.cpp -o /tmp/hurwitz-cover && /tmp/hurwitz-cover

Each takes a few seconds. The Magma files need Magma; the C++ programs need only a C++17 compiler.

## Lean formalisation

The [Lean project](lean/) contains proofs of Theorems A, B and C from stated hypotheses, the Hurwitz presentations, simple connectivity and the cohomology towers. The [guide to the proofs](lean/LeanSummary.pdf) shows which steps are checked in Lean and which results are assumed. [LaTeX source](lean/LeanSummary.tex)

The [current assumptions](lean/assumptions.txt) and [source comparison](lean/ExternalLean.md) summarize the remaining inputs and the Lean libraries used. The [external hypotheses for Theorems A and B](lean/Assumptions.pdf) give the precise statements used in Lean revision [`6b9b579`](https://github.com/fcale75/1.5/tree/6b9b579b089cc5cb90430ffcc095ad1cb6c285a1/lean) and their references in the literature. [LaTeX source](lean/Assumptions.tex) · [Bibliography](lean/Assumptions.bib)

## To come

Further computations for the Hurwitz group and the other lattices.

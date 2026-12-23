# The abelian congruence subgroup property in Lean

[Guide to the proofs](LeanSummary.pdf) · [LaTeX source](LeanSummary.tex) · [Detailed notes](Notes.md)

Page 1 maps the proofs of A, B and C. Click a numbered step to read its argument on pages 3–4 or a bracket to see the external inputs on page 2. Page 5 links to the Lean statements and covers the Hurwitz results and the cohomology towers.

| Result | Lean statement | Inputs and scope |
|---|---|---|
| Theorem A | [All integral levels](Weierstrass/TheoremA.lean) | The separate Weierstrass check constructs the curve. The geometric inputs are [Riemann–Roch for ample bundles, the index theorem and the dual variety](ACSP/AmpleInputs.lean), and [Picard representability](ACSP/PoincareRepresentability.lean). |
| Theorem B | [faithful_matching](ACSP/TheoremBMatching.lean) | [Odd ramification and exceptional groups](ACSP/TheoremBEpsilon.lean) use the comparison of local constants. [When all odd places split](ACSP/TheoremBQuaternionicCases.lean), Lean derives the conductor formula from [matching of exponents](ACSP/InfiniteSplitTransfers.lean) using the [newvector theorem proved here](ACSP/WhittakerConductor.lean). |
| Hurwitz group | [Presentations](ACSP/HurwitzPresentationTheorem.lean) and [simple connectivity](ACSP/HurwitzSimplyConnected.lean) | Lean assumes the open horoball cover and intersection bounds. The [covering calculation](../verification/verify-cover.cpp) is separate. |
| Cohomology towers | [Powers of 3 and 5](ACSP/HurwitzExactBinary.lean) and [Section 4](ACSP/RightOddTowerMatching.lean) | Exact dimensions also use centrality, the surface results and transfer at odd places. |
| Theorem C | [ACSP and failure of CSP](ACSP/TheoremCFaithful.lean) and [the dihedral quotient](ACSP/TheoremC.lean) | The rational case uses the earlier odd-place assumptions, omitted-place vanishing and geometry in odd characteristic. Base change uses the metaplectic results over the larger field. |

The [earlier assumptions note](Assumptions.pdf) ([source](Assumptions.tex), [bibliography](Assumptions.bib)) describes [revision 40a5390](https://github.com/fcale75/1.5/tree/40a539019b6f3c3dece220a8981d23f5ea9aaeb8/lean). Several results it takes as hypotheses are now proved in Lean. For the current inputs see the guide and the declarations above.

## Checking the proofs

With Elan installed, run these commands from the repository root. Lean and Mathlib are pinned to v4.34.1.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

[ACSP.lean](ACSP.lean) imports 6,595 modules. The recorded [audit](Audit.lean) for revision 926 covers 20,664 distinct declarations. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. External results appear as hypotheses in the statements. Comparing those hypotheses with the literature requires a separate mathematical check.

The ordinary build takes the Weierstrass model as an argument to [Theorem A](ACSP/TheoremAAmple.lean). The [separate check](Weierstrass/README.md#rechecking) supplies that model using a pinned checkout of the FLT project. The three final statements in that check report the same three axioms.

To compile the guide, run `pdflatex LeanSummary.tex` twice in this directory. The earlier assumptions note also uses BibTeX. Run `pdflatex Assumptions.tex`, `bibtex Assumptions`, then `pdflatex Assumptions.tex` twice.

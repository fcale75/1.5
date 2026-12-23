# The abelian congruence subgroup property in Lean

[Guide to the proofs](LeanSummary.pdf) · [LaTeX source](LeanSummary.tex) · [Current assumptions](assumptions.txt) · [External Lean sources](ExternalLean.md)

Page 1 maps the proofs of A, B and C. Click a bracket for the external results and references on page 2, or a numbered step for the Lean sources on page 3.

| Result | Lean statement | Inputs and scope |
|---|---|---|
| Theorem A | [All integral levels](PicardComparison/CubicTheoremA.lean) | Only the [positive-degree index assertion for nonample symmetric classes on Eⁿ, n ≥ 2, when the pair has no common splitting](PicardComparison/README.md#when-the-pair-splits). The combined check proves Picard representability, existence of the dual, Serre vanishing, Riemann–Roch on powers, [descent of concentration under double isogenies](PicardComparison/DoubleDescent.lean), descent to the quotients, and the classical Weil lift. |
| Theorem B | [faithful_matching](ACSP/TheoremBMatching.lean) | [Odd ramification and exceptional groups](ACSP/TheoremBEpsilon.lean) use the comparison of local constants. [When all odd places split](ACSP/TheoremBQuaternionicCases.lean), Lean derives the conductor formula from [matching of exponents](ACSP/InfiniteSplitTransfers.lean) using the [newvector theorem proved here](ACSP/WhittakerConductor.lean). |
| Hurwitz group | [Presentations](ACSP/HurwitzPresentationTheorem.lean) and [simple connectivity](ACSP/HurwitzSimplyConnected.lean) | Lean assumes the open horoball cover and intersection bounds. The [covering calculation](../verification/verify-cover.cpp) is separate. |
| Cohomology towers | [Powers of 3 and 5](ACSP/HurwitzExactBinary.lean) and [Section 4](ACSP/RightOddTowerMatching.lean) | Exact dimensions also use centrality, the surface results and transfer at odd places. |
| Theorem C | [ACSP and failure of CSP](ACSP/TheoremCFaithful.lean) and [the dihedral quotient](ACSP/TheoremC.lean) | The rational case uses the earlier odd-place assumptions, omitted-place vanishing and geometry in odd characteristic. Base change uses the metaplectic results over the larger field. |

The [external hypotheses for Theorems A and B](Assumptions.pdf) ([source](Assumptions.tex), [bibliography](Assumptions.bib)) describe the inputs to [revision d19eac0](https://github.com/fcale75/1.5/tree/d19eac0bd618e7d734f5cd2e980f8a9f70674d39/lean). The note identifies each result assumed from the literature and explains what Lean proves from it.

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

The [combined check for Theorem A](PicardComparison/README.md#recheck) uses the same pinned FLT sources and a pinned revision of OpenAI’s Lean library. With the path to the FLT checkout, run `lake env python3 WeilComparison/check.py --dual --theorem-a /path/to/fermats-last-theorem`. The [current list](assumptions.txt) records changes since the longer note.

To compile the guide, run `pdflatex LeanSummary.tex` twice in this directory. The assumptions note also uses BibTeX. Run `pdflatex Assumptions.tex`, `bibtex Assumptions`, then `pdflatex Assumptions.tex` twice.

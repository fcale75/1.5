# The abelian congruence subgroup property in Lean

Start with [Assumptions.pdf](Assumptions.pdf) ([LaTeX source](Assumptions.tex)). This nine-page note states the hypotheses for each case, gives the relevant theorem numbers and links to the Lean definitions. To compile it with the [bibliography](Assumptions.bib), run `pdflatex Assumptions.tex`, then `bibtex Assumptions`, then `pdflatex Assumptions.tex` twice in this directory.

**Theorem B.** Lean proves [both types](ACSP/TheoremBClassified.lean) from the explicit hypotheses A–H. The comparison of these hypotheses with the cited theorems was made by hand.

| Case | Inputs | Proof |
|---|---|---|
| Quaternion algebra ramified at an odd finite place | A–F | [odd_place](ACSP/TheoremBOddPlace.lean) |
| Quaternion algebra split at every odd finite place, outside the Hamilton case | A–E, G | [split_away](ACSP/TheoremBQuaternionicCases.lean) |
| Exceptional group | A–F, H | [exceptional_case](ACSP/TheoremBClassified.lean) |

**Theorem A.** Given the four geometric statements in [GeometricInputs](ACSP/GeometricCubic.lean), Lean constructs the character, proves its survival and obtains the Weil action. Section 7 of [Assumptions.pdf](Assumptions.pdf) records the hypotheses on the cubic curve and the index theorem, finite quotients, Picard varieties and the theta pairing. This revision assumes their application to the schemes and maps in the proof.

## Checking the proofs

With Elan installed, run these commands from the repository root. The project pins Lean and Mathlib to v4.34.1.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

[ACSP.lean](ACSP.lean) imports all 4,820 modules. [Audit.lean](Audit.lean) prints the axioms used by 13,911 declarations. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. The external results appear as hypotheses of the theorems, so the audit does not establish them.

[Detailed notes](Notes.md) trace individual deductions and give references. The Hurwitz computations in the parent directory are independent of these proofs.

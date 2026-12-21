# The abelian congruence subgroup property in Lean

Start with the [guide to the proofs](LeanSummary.pdf). Page 1 lists the results taken from the literature. Page 2 shows how the two arguments fit together.

**Theorem B.** Lean proves [both types](ACSP/TheoremBClassified.lean) from the explicit hypotheses A–H. The comparison of these hypotheses with the cited theorems was made by hand.

| Case | Inputs | Proof |
|---|---|---|
| Quaternion algebra ramified at an odd finite place | A–F | [odd_place](ACSP/TheoremBOddPlace.lean) |
| Quaternion algebra split at every odd finite place, outside the Hamilton case | A–E, G | [split_away](ACSP/TheoremBQuaternionicCases.lean) |
| Exceptional group | A–F, H | [exceptional_case](ACSP/TheoremBClassified.lean) |

**Theorem A.** Given the four geometric statements in [GeometricInputs](ACSP/GeometricCubic.lean), Lean constructs the character, proves its survival and obtains the Weil action. Deriving those statements from the literature remains open in this formalisation. They concern the cubic curve, quotients by finite subgroups, Picard varieties and the theta pairing. See pages 7–8 of the guide.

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

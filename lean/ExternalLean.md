# Which outside proofs can ACSP use?

The most promising source is [OpenAI’s Lean library](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean).
[AllLevels.lean](PicardComparison/AllLevels.lean) combines the local Weil
construction, the Weierstrass curve, and the universal Poincaré bundle.
[DualExistence.lean](PicardComparison/DualExistence.lean) proves the rest of I.3.
The [strongest version of Theorem A](PicardComparison/CubicTheoremA.lean)
uses only the positive-degree vanishing assertion of the index theorem for
nonample symmetric line bundles on Eⁿ, n ≥ 2, with E the projective cubic
y² + y = x³. This is now required only for
[pairs without a common splitting](PicardComparison/README.md#when-the-pair-splits).
[Degree zero](PicardComparison/SectionIndex.lean) and
[all degrees on the curve](PicardComparison/CurveIndex.lean) are proved.
It requires no input on quotients. [Riemann–Roch](PicardComparison/CubicRRModel.lean) is independent of the index theorem. Its proof uses
[Serre vanishing](PicardComparison/AmpleVanishing.lean),
[the value at the origin](PicardComparison/OriginEulerValue.lean) and
[the formula for pullback by endomorphisms](PicardComparison/EulerSelfMap.lean).
This includes inseparable isogenies.
The letters below refer to the [hypotheses](Assumptions.tex).

## Theorem A

* **Classical Weil representation.** The original theorem proved a comparison
  with *every* action satisfying the sign and covariance conditions.
  [WeilComparison](WeilComparison/README.md) now proves existence on a genuine
  double cover at every odd place and the reduction formula. I compiled the 132
  external files and the nine comparison files. All five final theorems report
  only propext, Classical.choice and Quot.sound. The last paragraph of
  Assumptions.tex describes the ordinary build before adding this optional proof.
  This comparison is separate from the two geometric hypotheses.
* **I.3, Picard scheme.** The [gluing theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodRelations/Picard/Moduli/Gluing.lean#L197-L209)
  represents the entire Picard functor modulo twists, including families over
  nonreduced schemes in characteristic two. [Poincare.lean](PicardComparison/Poincare.lean)
  proves `poincareExistence` by applying this result after identifying the
  two Picard groups and proving projectivity. The proof uses 327 OpenAI
  modules. The comparison of the parameter schemes preserves the classes
  of fibres. [The dual](PicardComparison/DualExistence.lean)
  uses a further 773 OpenAI modules. Lean proves the closed immersion,
  the dimension equality and both directions of the characterization of
  its points. The [proof of the converse](PicardComparison/README.md#why-translation-invariance-suffices)
  uses the different rates at which doubling scales invariant and symmetric
  classes. [Recheck instructions](PicardComparison/README.md#recheck)
  cover I.3 alone and the combined proof of Theorem A assuming I.1.
* **I.1, Euler characteristic and index.** The
  [reduction](PicardComparison/README.md#why-symmetric-polarizations-suffice)
  uses divisibility on the dual and integer-valued Euler polynomials.
  The auxiliary ample class can be taken symmetric and globally generated.
  [Translation](PicardComparison/TranslateIndex.lean) permits the other bundle
  to be symmetric too. When it is ample, [trace](PicardComparison/AmpleTrace.lean)
  gives higher vanishing, while [the Euler polynomial](PicardComparison/AmpleRoots.lean)
  has no positive root.
  [CoefficientComparison](PicardComparison/CoefficientComparison.lean) verifies
  that OpenAI’s abelian moduli library gives the same line bundles, vanishing
  statements and Euler characteristics as ACSP. The
  [Euler square calculation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Graph/EulerSquareNormalization.lean)
  treats a specific graph bundle with polarization and level data. It does
  not by itself give the square formula for every ample bundle in I.1.
  I found no direct proof of the index theorem for the nonample bundle.
  The [trace comparison](PicardComparison/TraceDescent.lean) and
  [comparison of index polynomials](PicardComparison/QuotientIndex.lean)
  now prove the index theorem on the quotients from the one on the powers.
  Their covering degrees are odd because E has no nonzero point of order two.
  The [product identity](PicardComparison/README.md#why-riemannroch-descends)
  gives χ(f*L)² = (deg f)² χ(L)² for all L, independently of Riemann–Roch
  on the target. [DualDegree](PicardComparison/DualDegree.lean) proves that
  an odd isogeny from a principally polarized source and its dual have
  equal degree. The key is to bound both dual kernels by characters for
  complementary factors of multiplication by the degree.
  [ImageRR](PicardComparison/ImageRR.lean) combines these facts to eliminate
  the last Riemann–Roch assumption on quotients.
  Diagonalization on Eⁿ could involve inseparable maps, so the same trace
  proof would require an additional argument there.

### What I would prove next for A

The [external product formula](PicardComparison/RowProduct.lean) now covers
arbitrary cohomological degrees, including mixed signs. It uses OpenAI's
[identification of the entire row](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/AbelianModuli/HilbertConstruction/Field/ExternalAllCechTensor.lean)
and a [dimension-shifting argument](PicardComparison/SingleRow.lean).
A common splitting of the two classes after an odd étale self-isogeny
suffices to reduce the index assertion to smaller powers. Diagonalizing
L alone would require a comparison for different ample directions.

There is a specific difficulty at 2. If the isogeny is inseparable,
dividing the trace by its degree is unavailable. A useful separate lemma
would handle a finite flat map f for which the direct image $f_*\mathcal O$ has a
filtration with all factors 𝒪. In that situation the projection formula
gives a filtration of $f_*(f^*L)$ with factors L. The least and greatest degrees
of nonzero cohomology of L survive in this filtered bundle. For the least
degree use the first copy of L as a subbundle, and for the greatest use
the last copy as a quotient. The long exact sequences then give the
assertion by induction. This would descend concentration in one degree.

This is a plan. We still need the actual filtration for the relevant
2-power factors, diagonalization, and a comparison of the root count for different ample directions.
In particular, diagonalizing one form does not diagonalize a second
arbitrary form.

## Theorem B

| Input | What the search turned up |
|---|---|
| A and B | No matching proof of higher-rank centrality or of the adelic metaplectic kernel for the groups in the paper. A local double cover does not compute the kernel of restriction to rational points. |
| C and D | No matching construction of the required tower of Picard modular surfaces with its Hecke actions and the required cohomology vanishing. |
| E | No matching transfer with compatible Galois representations for arbitrary totally real fields. A proof about modular forms over the rationals does not suffice. |
| F and G | [Local GL₂](https://tianyipeng.github.io/fermats-last-theorem/areas/LocalGL2.html) and [Kirillov functions](https://tianyipeng.github.io/fermats-last-theorem/def/LocalGL2_Kirillov.html) provide useful local mathematics. I did not find the comparison of exponents with the Artin conductor, or the integral comparison required at 2. [Langlands’s second main lemma](https://arxiv.org/abs/2609.30301) concerns local constants and is a different assertion. |
| H | For a specified Albert group, the [faithful version](ACSP/TheoremBMatching.lean) already asks only for the given action to be a faithful model. Applying it to an abstract form of type F₄ still requires the classification. |

For B I would keep the global theorems A–E as named inputs for now.
For G the [exact inertia formula](ACSP/HilbertAuxiliaryInertia.lean)
is now short. It asks for one basis in which every inertia element acts
through the two inducing characters on inverse local units. The
correspondence is an input, so this formula cannot be deduced from the
inducing functional alone. I would prove the comparison of conventions
locally once a formalized correspondence with principal series
compatibility is available. The integral comparison at 2 is separate.

**Change made to G.** [PrincipalInertia](ACSP/HilbertAuxiliaryInertia.lean)
now requires the formula only at [degree-one places away from 2](ACSP/ParityFrobenius.lean),
with the rational prime fixed by the place. The corresponding paragraph in
Assumptions.tex still states the earlier, stronger sufficient hypothesis.
The separate semistable and integral comparison theorems at 2 are unchanged.
The modified file and its first application were compiled from source.
Lean's kernel then rechecked 2,295 declarations from the 157 affected modules,
including `TheoremB.faithful_matching`, using the new definition.

This inventory is based on the statements and proofs I could locate. A negative
search result is not evidence that formalizing the theorem is impossible.

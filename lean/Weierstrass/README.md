# Theorem A with the Weierstrass curve constructed in Lean

[TheoremA.lean](TheoremA.lean) supplies the curve for [Theorem A](../ACSP/TheoremAAmple.lean).
The existence and point law of the curve have been proved here, including
in characteristic two. Lean also [constructs the finite subgroup quotients](../ACSP/FreeQuotientExistence.lean).
Lean proves the dimension formulas for finite covers and products.
It computes degree from the rank of a finite flat morphism and proves the
composition, product and kernel length formulas.
The [degree of multiplication by a positive integer](../ACSP/AmpleCubicDilation.lean) follows from the odd torsion count and Riemann–Roch for powers of the origin divisor.
Lean proves that the [origin on this cubic gives a principal polarization](../ACSP/CubicOriginPrincipal.lean), including triviality of the kernel on nonreduced schemes. The product of principal polarizations is principal.
Lean constructs the dual homomorphism by pullback and identifies the dual of a principally polarized variety with the original variety. For each finite étale quotient used here, Lean [proves the degree formula for the dual](../ACSP/EtaleDualDegree.lean) and [constructs an ample class on the quotient](../ACSP/ReverseAmple.lean).
Lean [proves that Euler characteristics scale by the degree](../ACSP/PicardIndexInputs.lean) on these covers. Lean also [proves polynomiality](../ACSP/SnapperIndexInputs.lean) of \(\chi(L+nH)\) for ample \(H\) from [cohomological finiteness](../ACSP/LineCohomologyFinite.lean), also proved in Lean. The proof of A uses [Riemann–Roch for ample bundles, the index theorem and the dual variety](../ACSP/AmpleInputs.lean) and the
existence of the Poincaré bundle. Lean [proves the needed nondegeneracy of the theta pairing](../ACSP/ThetaOddStabilizer.lean) for the odd quotient.
The additional theorem `with_weierstrass_classical` starts with any characteristic-zero action satisfying the sign and covariance conditions. [Preservation of the lattice](../ACSP/WeilIsometry.lean) is proved in Lean. Existence of the characteristic-zero action is external to this comparison.

For any faithful integral model `with_weierstrass_all_levels` produces, inside any prescribed principal congruence subgroup, a single congruence subgroup working for every odd place. For each place the same injection works for the intrinsic action and for the reduction of every signed characteristic-zero realization.

## Why the group law is the right one

The paper uses the coordinates of points on \(y^2+y=x^3\).
An abstract group isomorphism on rational points alone would leave open
which point corresponds to a given pair \((x,y)\).

1. The [FLT formalization of the projective Weierstrass model](https://tianyipeng.github.io/fermats-last-theorem/areas/WeierstrassProjModel.html)
   proves properness, geometric integrality, and a natural group law on
   points over test schemes. [GroupBridge.lean](GroupBridge.lean) gives the
   representing scheme its group structure by Yoneda.
2. On \(Z\ne0\), [ChartBridge.lean](ChartBridge.lean) identifies the
   two homogeneous fractions \(X/Z,Y/Z\) with the affine generators.
   [PointBridge.lean](PointBridge.lean) proves that evaluation at
   \((x,y)\) gives exactly the point with these coordinates under the
   group isomorphism.
3. The affine coordinate ring is free of rank two over \(k[x]\), so its
   dimension is one. Over an algebraically closed field, every closed
   point has a translate in this chart. [CurveOpenDimension.lean](CurveOpenDimension.lean)
   uses this to compute the dimension of the whole group.
4. [WeierstrassBridge.lean](WeierstrassBridge.lean) takes dimension to
   mean Krull dimension and proves the precise
   [model used in A](../ACSP/WeierstrassGroupScheme.lean) for every
   nonsingular Weierstrass equation over an algebraically closed field.
   The degree and polarization data play no role in this proof.

## Rechecking

The ordinary ACSP build does not fetch the FLT repository. With ACSP
built, run the following from the Lean project directory, using a checkout
of [this revision](https://github.com/TianyiPeng/fermats-last-theorem/tree/9e5f05a13048588eeef806e16f4cb2161801bc8a).

```sh
lake env python3 Weierstrass/check.py /path/to/fermats-last-theorem
```

The script checks the file hashes in [sources.txt](sources.txt), then
builds the 210 required source files and the six files here in a fresh
directory. Eight upstream files need a change to polynomial coefficient
notation for Mathlib 4.34.1. The checkout remains untouched. The last two
checks print the axioms for the model and for all three versions of Theorem A. Each uses only
`propext`, `Classical.choice` and `Quot.sound`. The mathematical inputs
listed above are arguments of the theorem.

The FLT sources are copyright 2026 Anthropic, PBC and other contributors,
under Apache 2.0. The check includes the upstream
[LICENSE](https://github.com/TianyiPeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/LICENSE),
[NOTICE](https://github.com/TianyiPeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/NOTICE)
and [attributions](https://github.com/TianyiPeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/ATTRIBUTION.md).
The construction in GroupBridge adapts the argument of
[RelativeGroupLawGrpObj](https://github.com/TianyiPeng/fermats-last-theorem/blob/9e5f05a13048588eeef806e16f4cb2161801bc8a/Definitions/Def_AlgebraicGeometry_RelativeGroupLawGrpObj.lean)
to the law supplied for the Weierstrass model.

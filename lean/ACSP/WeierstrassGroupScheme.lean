import ACSP.EllipticEndomorphismBound

/-! # The projective group curve of a nonsingular Weierstrass equation

The affine coordinate ring, evaluation at a point, and the group law
on affine points together with infinity are those of Mathlib.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap Index
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap HamiltonCurve PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
open WeierstrassCurve

variable {k : Type} [Field k]

def affineScalars (W : WeierstrassCurve k) : k →+* W.toAffine.CoordinateRing :=
  ((Affine.CoordinateRing.mk W.toAffine).comp Polynomial.C).comp Polynomial.C

def affineEvaluation (W : WeierstrassCurve k) {x y : k}
    (h : W.toAffine.Nonsingular x y) : W.toAffine.CoordinateRing →+* k :=
  AdjoinRoot.evalEval (p := W.toAffine.polynomial) (x := x) (y := y) h.1

def weierstrassModel (D : AbelianInvariants k) : Prop :=
  ∀ (W : WeierstrassCurve k) [W.IsElliptic],
    ∃ (E : Over (Spec (CommRingCat.of k))) (_ : GrpObj E) (_ : IsProper E.hom)
      (_ : GeometricallyIntegral E.hom)
      (u : Multiplicative W.toAffine.Point ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
      (j : Spec (CommRingCat.of W.toAffine.CoordinateRing) ⟶ E.left) (_ : IsOpenImmersion j),
      D.dim E = 1 ∧ j ≫ E.hom = Spec.map (CommRingCat.ofHom (affineScalars W)) ∧
      ∀ x y h, Spec.map (CommRingCat.ofHom (affineEvaluation W h)) ≫ j =
        (u (.ofAdd (.some x y h))).left

theorem cubic_evaluation {x y : k} (h : (HamiltonCurve.E k).toAffine.Nonsingular x y) :
    affineEvaluation (HamiltonCurve.E k) h = Pole.value h := rfl

theorem cubic_scalars : affineScalars (HamiltonCurve.E k) = Pole.scalar k := rfl

end
end ACSP.Inversion.ProjectivePair.Cech

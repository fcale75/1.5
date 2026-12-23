import ACSP.NonzeroCoverEuler

/-! # The pullback polarization and its degree -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open Arithmetic.HamiltonSplit TateQuotient CurveMap FiniteDegree
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)
variable [CharP k 2] [IsAlgClosed k] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
variable [IsProper Y.hom] [AlgebraicGeometry.IsIntegral Y.left]

open Inversion.Index

theorem DualVariety.polar_pull (f : X ⟶ Y) [IsMonHom f] (b : B) :
    D.polar (Q.pullClass P f.left b) = f ≫ E.polar b ≫ D.dual E f := by
  apply proper_ext
  intro x
  apply D.cl_injective
  rw [D.polar_eval,← Category.assoc,← Category.assoc,D.dual_eval,E.polar_eval,
    map_sub,pull_translate f P Q]

theorem DualVariety.pull_square (cx : ClassicalCohomology X) (cy : ClassicalCohomology Y)
    (dim : numericalDimension X = numericalDimension Y)
    (f : X ⟶ Y) [IsMonHom f] (b : B) :
    coherentEuler X.hom (numericalDimension X) (P.rep (Q.pullClass P f.left b)) ^ 2 =
      (degree f.left : ℤ) * coherentEuler Y.hom (numericalDimension Y) (Q.rep b) ^ 2 *
        (degree (D.dual E f).left : ℤ) := by
  rw [cx.rr P S D,cy.rr Q T E,D.polar_pull E,← Category.assoc,
    FiniteDegree.multiply (dim.trans E.dimension.symm) (E.dimension.trans (dim.symm.trans D.dimension.symm)),
    FiniteDegree.multiply dim E.dimension.symm,Nat.cast_mul,Nat.cast_mul]

omit [GrpObj X] [GrpObj Y] [IsProper X.hom] [IsProper Y.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [CharP k 2] [IsAlgClosed k] in
theorem scale_degree_cancel {x y : ℤ} {d e : ℕ} (ne : x ≠ 0) (scale : x = d * y)
    (sq : x ^ 2 = d * y ^ 2 * e) : e = d := by
  have nz : (d : ℤ) * y ^ 2 ≠ 0 := by
    rw [pow_two,← _root_.mul_assoc,← scale]
    exact mul_ne_zero ne (show y ≠ 0 from fun z => ne (by rw [scale,z,Int.mul_zero]))
  have eq : (e : ℤ) = d := by
    apply mul_left_cancel₀ nz
    rw [← sq,scale]
    ring
  exact_mod_cast eq

end
end ACSP.Polarization

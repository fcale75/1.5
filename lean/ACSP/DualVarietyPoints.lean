import ACSP.IntrinsicPolarization
import ACSP.ClassifyingOriginFibre
import ACSP.PicardDualPull

/-! # The closed dual in the Picard scheme, without a law for dual maps -/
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

structure DualVariety (P : PicardSystem X.left A)
    (S : PicardProducts X) where
  B : Over (Spec (CommRingCat.of k))
  [grp : GrpObj B]
  [proper : IsProper B.hom]
  [integral : AlgebraicGeometry.IsIntegral B.left]
  W : Type
  [groupW : AddCommGroup W]
  points : Multiplicative W ≃* (pt ⟶ B)
  incl : W →+ A
  inj : Function.Injective incl
  image : ∀ a, a ∈ incl.range ↔ ∀ x : pt ⟶ X,
    P.pullClass P (rightTranslate x).left a = a
  closed : closedDual points incl S P.rep
  dimension : numericalDimension B = numericalDimension X

attribute [local instance] DualVariety.grp DualVariety.proper DualVariety.integral
  DualVariety.groupW PicardProducts.c PicardProducts.a
variable (D : DualVariety P S) (E : DualVariety Q T)

def DualVariety.cl (x : pt ⟶ D.B) : A :=
  D.incl (D.points.symm x).toAdd

theorem DualVariety.cl_point (w : D.W) : D.cl (D.points (.ofAdd w)) = D.incl w := by
  rw [cl,D.points.symm_apply_apply]
  rfl

theorem DualVariety.cl_injective : Function.Injective D.cl := by
  intro x y h
  exact D.points.symm.injective (congrArg Multiplicative.ofAdd (D.inj h))

theorem DualVariety.cl_one : D.cl 1 = 0 := by
  simp [cl]

theorem DualVariety.fixed (x : pt ⟶ D.B) (t : pt ⟶ X) :
    P.pullClass P (rightTranslate t).left (D.cl x) = D.cl x :=
  (D.image _).mp ⟨_,rfl⟩ t

theorem DualVariety.of_fixed (a : A)
    (h : ∀ t : pt ⟶ X, P.pullClass P (rightTranslate t).left a = a) :
    ∃ x : pt ⟶ D.B, D.cl x = a := by
  obtain ⟨w,rfl⟩ := (D.image a).mpr h
  exact ⟨_,D.cl_point w⟩

end
end ACSP.Polarization

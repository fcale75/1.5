import ACSP.DualFiniteReflection
import ACSP.NormalizePolarMap

/-! # Extending the degree formula for dual isogenies to arbitrary homomorphisms
from a principally polarized source of the same dimension -/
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

def HasDual (k : Type) [Field k] : Prop :=
  ∀ {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left] {A : Type} [AddCommGroup A]
    (P : PicardSystem X.left A) (S : PicardProducts X), Nonempty (DualVariety P S)

/-- Only required for isogenies. The degree is the finite flat rank. -/
def DualIsogenyDegrees (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : Prop :=
  ∀ {X Y : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    [IsProper X.hom] [IsProper Y.hom] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral Y.left] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {P : PicardSystem X.left A} {Q : PicardSystem Y.left B}
    {S : PicardProducts X} {T : PicardProducts Y} (D : DualVariety P S) (E : DualVariety Q T),
    numericalDimension X = numericalDimension Y → ∀ (f : X ⟶ Y) [IsMonHom f],
      IsFinite f.left → degree (D.dual E f).left = degree f.left

variable (univ : poincareExistence k) (hd : HasDual k) (iso : DualIsogenyDegrees k)
include D univ hd iso

theorem DualVariety.relative_degree (a : A)
    (pr : (invariants k).principal (X := X) (P.rep a))
    (dim : numericalDimension X = numericalDimension Y) (f : X ⟶ Y) [IsMonHom f] :
    ∃ (g : E.B ⟶ X) (_ : IsMonHom g), degree g.left = degree f.left ∧
      ∀ y : pt ⟶ E.B, P.pullClass P (rightTranslate (y ≫ g)).left a - a =
        Q.pullClass P f.left (E.cl y) := by
  have d := E.dimension.trans dim.symm
  obtain ⟨g,hg,deg,act⟩ := D.normalize a pr d (D.dual E f)
  have law (y : pt ⟶ E.B) : P.pullClass P (rightTranslate (y ≫ g)).left a - a =
      Q.pullClass P f.left (E.cl y) := (act y).trans (D.dual_eval E f y)
  refine ⟨g,hg,?_,law⟩
  by_cases fin : IsFinite f.left
  · exact deg.trans (iso D E dim f fin)
  have zero : degree f.left = 0 := by
    by_contra h
    exact fin (of_nonzero h).1
  rw [zero]
  by_contra h
  have := PrimeProduct.commutes E.B 2
  obtain ⟨C,c,R,⟨W⟩⟩ := LineHom.picardGroupFunctor.varieties univ E.B
  obtain ⟨F⟩ := hd R W
  have nz : degree (F.dual D g).left ≠ 0 := by
    rw [iso F D d g (of_nonzero h).1]
    exact h
  exact fin (D.reflect_finite E F a pr f g law (of_nonzero nz).1)

end
end ACSP.Polarization

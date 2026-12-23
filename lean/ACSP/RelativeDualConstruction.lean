import ACSP.DualDegreeExtension

/-! # The relative dual homomorphism via the principal polarization of its source -/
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

theorem DualVariety.abelianDual (univ : poincareExistence k) (hd : HasDual k)
    (iso : DualIsogenyDegrees k) (D : DualVariety P S) :
    Nonempty (AbelianDual (invariants k) P S) := by
  refine ⟨{
    B := D.B
    W := D.W
    points := D.points
    incl := D.incl
    inj := D.inj
    image := D.image
    closed := D.closed
    dimension := D.dimension
    dual := ?_ }⟩
  intro Y _ _ _ B _ Q a pr dim f hom
  have := PrimeProduct.commutes Y 2
  obtain ⟨_,_,_,⟨T⟩⟩ := LineHom.picardGroupFunctor.varieties univ Y
  obtain ⟨E⟩ := hd Q T
  obtain ⟨g,hg,d,act⟩ := E.relative_degree D univ hd iso a pr dim f
  refine ⟨g,hg,d,?_⟩
  intro w
  have e := act (D.points (.ofAdd w))
  rw [D.cl_point] at e
  exact e.symm

end
end ACSP.Polarization

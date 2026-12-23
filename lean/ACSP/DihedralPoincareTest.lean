import ACSP.DihedralAxisTest

/-! # The two nonzero entries of the Poincaré factor -/
namespace ACSP.Arithmetic.Dihedral
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
open ACSP.Arithmetic.HamiltonSplit TateQuotient CurveMap
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {E X : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj X]
    {I : Type} [DecidableEq I] (p : I → (X ⟶ E)) [∀ i, IsMonHom (p i)]
    (prod : IsLimit (Fan.mk (f := fun _ : I => E) X p))
    {A C : Type} [AddCommGroup A] [AddCommGroup C]
    (R : PicardSystem E.left A) (Q : PicardSystem X.left C)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def crossClass (a : A) (u v : I) : C :=
  R.pullClass Q (p u * p v).left a - R.pullClass Q (p u).left a - R.pullClass Q (p v).left a

variable [IsAlgClosed k] [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    [GeometricallyIntegral E.hom] [IsCommMonObj E] (S : PicardProducts E)

include S in
theorem test_cross (i : I) (z : pt ⟶ X) (a : A) {u v : I} (ne : u ≠ v) :
    axisTest p prod R Q i z (crossClass p R Q a u v) =
      if i = u then changeAt R (z ≫ p v) a else
      if i = v then changeAt R (z ≫ p u) a else 0 := by
  have : IsMonHom (p u * p v) := by rw [CategoryTheory.Hom.mul_def]; infer_instance
  rw [crossClass,map_sub,map_sub,test_coordinate,test_coordinate,test_row,comp_mul,
    axis_map,axis_map,comp_mul,change_mul R S]
  by_cases h : i = u
  · subst i
    simp [Ne.symm ne,Over.id_left,R.pull_id]
  by_cases g : i = v
  · subst i
    simp [ne,Ne.symm ne,Over.id_left,R.pull_id]
  simp [h,g,Ne.symm h,Ne.symm g,R.at_one]

end
end ACSP.Arithmetic.Dihedral

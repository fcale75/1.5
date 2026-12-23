import ACSP.DihedralPointDifference

/-! # Reading a polarization one axis at a time -/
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

def axisTest (i : I) (z : pt ⟶ X) : C →+ A :=
  (Q.pullClass R (axis p prod i).left).comp (changeAt Q z)

omit [∀ i, IsMonHom (p i)] in
theorem test_row (i : I) (z : pt ⟶ X) (b : X ⟶ E) [IsMonHom b] (a : A) :
    axisTest p prod R Q i z (R.pullClass Q b.left a) =
      R.pullClass R (axis p prod i ≫ b).left (changeAt R (z ≫ b) a) := by
  rw [axisTest,AddMonoidHom.comp_apply,change_value,← R.pull_comp Q Q,
    ← Over.comp_left,translate_natural,Over.comp_left,R.pull_comp R Q,← map_sub,
    ← R.pull_comp Q R,Over.comp_left,change_value]

omit [GrpObj X] [∀ i, IsMonHom (p i)] in
theorem axis_map (i j : I) :
    axis p prod i ≫ p j = if j = i then 𝟙 E else 1 :=
  Fan.IsLimit.fac prod _ j

theorem test_coordinate (i : I) (z : pt ⟶ X) (j : I) (a : A) :
    axisTest p prod R Q i z (R.pullClass Q (p j).left a) =
      if j = i then changeAt R (z ≫ p j) a else 0 := by
  rw [test_row,axis_map]
  split
  · exact R.pull_id _
  exact R.at_one R _

variable [Fintype I]

def principalClass (a : A) := ∑ i, R.pullClass Q (p i).left a

theorem test_principal (i : I) (z : pt ⟶ X) (a : A) :
    axisTest p prod R Q i z (principalClass p R Q a) = changeAt R (z ≫ p i) a := by
  rw [principalClass,map_sum]
  simp [test_coordinate]

end
end ACSP.Arithmetic.Dihedral

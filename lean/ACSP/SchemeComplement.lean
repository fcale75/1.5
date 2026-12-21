import ACSP.PowerKernelGroup
import ACSP.LineSchemeRetract
import ACSP.HomOfPoints

/-! # The complementary factor of an idempotent endomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {Z X : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 2200000

theorem integral_retract [AlgebraicGeometry.IsIntegral Z.left]
    (j : X ⟶ Z) (r : Z ⟶ X) (e : j ≫ r = 𝟙 X) : AlgebraicGeometry.IsIntegral X.left := by
  have eq : j.left ≫ r.left = 𝟙 X.left := congrArg Over.Hom.left e
  have sur : Function.Surjective r.left := by
    intro x
    exact ⟨j.left x,congrArg (fun f : X.left ⟶ X.left => f x) eq⟩
  have := reduced_retract j.left r.left eq
  have : IrreducibleSpace X.left := sur.irreducibleSpace r.left.continuous
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable [IsAlgClosed k] [CharP k 2] [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] [IsCommMonObj Z]

theorem complement_of_projector (f : Z ⟶ Z) [IsMonHom f] (sq : f ≫ f = f) :
    ∃ (X : Over (Spec (CommRingCat.of k))) (_ : GrpObj X) (j : X ⟶ Z) (r : Z ⟶ X),
      IsMonHom j ∧ IsMonHom r ∧ j ≫ r = 𝟙 X ∧ r ≫ j = 𝟙 Z / f ∧
      IsProper X.hom ∧ AlgebraicGeometry.IsIntegral X.left := by
  let X := equalizer (f^1) (1 : Z ⟶ Z)
  let j : X ⟶ Z := equalizer.ι (f^1) (1 : Z ⟶ Z)
  let _ : GrpObj X := PowerKernel.group f 1
  have mono : Mono j := inferInstanceAs (Mono (equalizer.ι (f^1) (1 : Z ⟶ Z)))
  have jm : IsMonHom j := PowerKernel.inclusion_hom f 1
  have kill : j ≫ f = 1 := by simpa only [pow_one] using PowerKernel.killed_power f 1
  have eq : (𝟙 Z / f) ≫ f^1 = (𝟙 Z / f) ≫ (1 : Z ⟶ Z) := by
    rw [pow_one,div_eq_mul_inv,mul_comp,GrpObj.inv_comp,sq,Category.id_comp,
      mul_inv_cancel,comp_one]
  let r : Z ⟶ X := equalizer.lift (𝟙 Z / f) eq
  have out : r ≫ j = 𝟙 Z / f := equalizer.lift_ι _ _
  have inside : j ≫ r = 𝟙 X := by
    apply (cancel_mono j).mp
    rw [Category.assoc,out,div_eq_mul_inv,comp_mul,GrpObj.comp_inv,kill,inv_one,
      _root_.mul_one,Category.comp_id,Category.id_comp]
  have proper := proper_retract j r inside
  have rm : IsMonHom r := by
    apply SquareZero.hom_of_points
    intro x y
    apply (cancel_mono j).mp
    rw [mul_comp _ _ j,Category.assoc,Category.assoc,Category.assoc,out,
      GrpObj.comp_div,GrpObj.comp_div,GrpObj.comp_div,mul_comp x y f,
      Category.comp_id,Category.comp_id,Category.comp_id,mul_div_mul_comm]
  exact ⟨X,_,j,r,jm,rm,inside,out,proper,integral_retract j r inside⟩

end
end ACSP.Inversion.ProjectivePair.Cech

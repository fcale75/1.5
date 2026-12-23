import ACSP.PrimeProductCommutes
import ACSP.PicardSystem

/-! # Translation differences for arbitrary families of points -/
namespace ACSP.Polarization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {k : Type} [Field k] {X P T U : Over (Spec (CommRingCat.of k))}

variable [GrpObj X] [GrpObj P]
    [IsProper X.hom] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    [IsAlgClosed k] [CharP k 2]

/-- Even if the origins do not match, translation in the source induces a
translation in the target. The formula holds on nonreduced test schemes. -/
theorem translate (f : P ⟶ X) (y v : U ⟶ P) :
    ((y * v) ≫ f) = ((y ≫ f) / ((1 : U ⟶ P) ≫ f)) * (v ≫ f) := by
  let d : P ⟶ X := f / ((1 : P ⟶ P) ≫ f)
  have eval {V : Over (Spec (CommRingCat.of k))} (t : V ⟶ P) :
      t ≫ d = (t ≫ f) / ((1 : V ⟶ P) ≫ f) := by
    unfold d
    rw [GrpObj.comp_div, ← Category.assoc, comp_one]
  have : IsMonHom d := by
    apply Inversion.PrimeProduct.hom_of_points 2
    intro x z
    rw [eval, eval, eval, div_eq_iff_eq_mul.mp (Rigidity.difference f x z),
      _root_.mul_div_assoc]
  have h := mul_comp y v d
  rw [eval, eval, eval, ← _root_.mul_div_assoc] at h
  exact (div_left_inj.mp h)

end
end ACSP.Polarization

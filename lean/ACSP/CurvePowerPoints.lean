import ACSP.CurveMapShift

/-! # Points and coordinate axes of a product of elliptic curves -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
open Inversion.ProjectivePair.Cech.OddCohomology LocalFrameMap PicardSystem
noncomputable section
open scoped Classical
variable {k J : Type} [Field k]
    {E Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj Y]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : J → (Y ⟶ E)) [∀ i, IsMonHom (p i)]
    (product : IsLimit (Fan.mk (f := fun _ : J => E) Y p))
set_option maxHeartbeats 2100000
namespace CurveMap
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

def tuple (x : Multiplicative (J → Points k)) : pt ⟶ Y :=
  Fan.IsLimit.lift product (fun i => c (.ofAdd (x.toAdd i)))

omit [GrpObj Y] [∀ i, IsMonHom (p i)] in
theorem coordinate (x : Multiplicative (J → Points k)) (i : J) :
    tuple c p product x ≫ p i = c (.ofAdd (x.toAdd i)) :=
  Fan.IsLimit.fac product _ i

def labels : Multiplicative (J → Points k) ≃* (pt ⟶ Y) where
  toFun := tuple c p product
  invFun y := .ofAdd fun i => (c.symm (y ≫ p i)).toAdd
  left_inv x := by
    apply Multiplicative.toAdd.injective
    funext i
    change (c.symm (tuple c p product x ≫ p i)).toAdd = x.toAdd i
    rw [coordinate,c.symm_apply_apply]
    rfl
  right_inv y := by
    apply Fan.IsLimit.hom_ext product
    intro i
    exact (coordinate c p product _ i).trans (c.apply_symm_apply _)
  map_mul' x y := by
    apply Fan.IsLimit.hom_ext product
    intro i
    change _ ≫ p i = _ ≫ p i
    rw [mul_comp,coordinate,coordinate,coordinate,← map_mul]
    rfl

variable [DecidableEq J]

def axis (i : J) : E ⟶ Y :=
  Fan.IsLimit.lift product (fun l => if l = i then 𝟙 E else 1)

theorem on_axis (i : J) (x : Points k) :
    c (.ofAdd x) ≫ axis p product i = labels c p product (.ofAdd (Pi.single i x)) := by
  apply Fan.IsLimit.hom_ext product
  intro l
  have h : axis p product i ≫ p l = if l = i then 𝟙 E else 1 :=
    Fan.IsLimit.fac product _ l
  change (c (.ofAdd x) ≫ axis p product i) ≫ p l = tuple c p product _ ≫ p l
  rw [Category.assoc,h,coordinate]
  change _ = c (.ofAdd ((Pi.single i x : J → Points k) l))
  rw [Pi.single_apply]
  split
  · exact Category.comp_id _
  · rw [comp_one,ofAdd_zero,map_one]

end CurveMap
end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

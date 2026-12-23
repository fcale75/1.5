import DualPoints
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.BiAPI

/-! # The fibres of a biadditive line bundle are translation invariant -/
namespace ACSP.PicardDual
open CategoryTheory AlgebraicGeometry MonObj
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open AGp
noncomputable section
attribute [local implicit_reducible] AGp.over
set_option maxHeartbeats 650000
variable {k : Type} [Field k] {A D : AGp (Sp k)} {p : Bi A D}
local notation "pt" => Over.mk (𝟙 (Sp k))

def sectionOf (t : pt ⟶ A.over) : Sec A (𝟙 (Sp k)) := ⟨t.left,t.w⟩

theorem atPoint (p : Bi A D) (y : pt ⟶ D.over) :
    (atPt A.alg y).picMap p = p.row (sectionOf y) := by
  rw [Bi.row,Bi.eval,Sec.hom_tup]
  rfl

theorem row_fixed (h : IsBi A D p) (y : Sec D (𝟙 (Sp k))) (t : pt ⟶ A.over) :
    (𝟙 A.over * (Over.homMk A.alg.π (Category.comp_id _) ≫ t) : A.over ⟶ A.over).left.picMap
      (p.row y) = p.row y := by
  let s := sectionOf t
  let b := Sec.res A.alg.π s
  have z : b.hom.picMap (p.row y) = 0 := by
    change (A.alg.π ≫ s.hom).picMap (p.row y) = _
    rw [← Scheme.Hom.picMap_picMap,show s.hom.picMap (p.row y) = 0 from
      (Sp k).pic_subsingleton.elim _ _,map_zero]
  change (Sec.identity A + b).hom.picMap (p.row y) = _
  rw [Bi.picMap_row,h.add_left,← Bi.picMap_row p b,z,add_zero]
  rfl

end
end ACSP.PicardDual
#print axioms ACSP.PicardDual.row_fixed

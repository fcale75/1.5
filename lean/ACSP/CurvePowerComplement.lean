import ACSP.CurvePowerPoints
import ACSP.ProjectedLatticeKernel
import ACSP.HomOfPoints

/-! # Inserting and deleting a block of coordinates on the elliptic power -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap
open Inversion HamiltonCurve ProjectivePair
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion.ProjectivePair.Cech
noncomputable section
open scoped Classical
variable {k I J : Type} [Field k] [CharP k 2] [IsAlgClosed k] [DecidableEq I] (i : I)
    {E P Y : Over (Spec (CommRingCat.of k))} [GrpObj E] [GrpObj P] [GrpObj Y]
    [IsProper P.hom] [IsProper Y.hom] [IsReduced P.left] [IsReduced Y.left]
    (c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    (p : I × J → (P ⟶ E)) [∀ j, IsMonHom (p j)]
    (full : IsLimit (Fan.mk (f := fun _ : I × J => E) P p))
    (u : J × {j : I // j ≠ i} → (Y ⟶ E)) [∀ j, IsMonHom (u j)]
    (part : IsLimit (Fan.mk (f := fun _ : J × {j : I // j ≠ i} => E) Y u))
local notation "V" => labels c p full
local notation "U" => labels c u part
set_option maxHeartbeats 2400000

theorem blocks :
    ∃ (a : Y ⟶ P) (b : P ⟶ Y), IsMonHom a ∧ IsMonHom b ∧
      (∀ x, U (.ofAdd x) ≫ a = V (.ofAdd (insertOther i x))) ∧
      (∀ x, V (.ofAdd x) ≫ b = U (.ofAdd (dropFactor i x))) ∧ a ≫ b = 𝟙 Y := by
  let col (l : I × J) : Y ⟶ E :=
    if h : l.1 = i then 1 else u (l.2,⟨l.1,h⟩)
  let row (l : J × {j : I // j ≠ i}) := p (l.2.val,l.1)
  let a : Y ⟶ P := Fan.IsLimit.lift full col
  let b : P ⟶ Y := Fan.IsLimit.lift part row
  have ins (x) : U (.ofAdd x) ≫ a = V (.ofAdd (insertOther i x)) := by
    apply Fan.IsLimit.hom_ext full
    intro l
    have eq : a ≫ p l = col l := Fan.IsLimit.fac full col l
    change (tuple c u part (.ofAdd x) ≫ a) ≫ p l =
      tuple c p full (.ofAdd (insertOther i x)) ≫ p l
    rw [Category.assoc,eq,coordinate]
    change _ = c (.ofAdd (insertOther i x l))
    by_cases e : l.1 = i
    · simp [col,insertOther,e,comp_one]
    simp [col,insertOther,e]
    exact coordinate c u part (.ofAdd x) (l.2,⟨l.1,e⟩)
  have del (x) : V (.ofAdd x) ≫ b = U (.ofAdd (dropFactor i x)) := by
    apply Fan.IsLimit.hom_ext part
    intro l
    have eq : b ≫ u l = row l := Fan.IsLimit.fac part row l
    change (tuple c p full (.ofAdd x) ≫ b) ≫ u l =
      tuple c u part (.ofAdd (dropFactor i x)) ≫ u l
    rw [Category.assoc,eq,coordinate,coordinate]
    rfl
  refine ⟨a,b,SquareZero.hom_of_labels U V a _ ins,SquareZero.hom_of_labels V U b _ del,
    ins,del,?_⟩
  apply LocalFrameMap.proper_ext
  intro x
  obtain ⟨y,rfl⟩ := (U).surjective x
  rw [← Category.assoc,show U y ≫ a = _ from ins y.toAdd,del,drop_insert,Category.comp_id]
  rfl

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap

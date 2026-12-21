import ACSP.CurvePowerPoints
import ACSP.QuotientSelectedFactor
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
    (u : J → (Y ⟶ E)) [∀ j, IsMonHom (u j)]
    (part : IsLimit (Fan.mk (f := fun _ : J => E) Y u))
local notation "V" => labels c p full
local notation "U" => labels c u part
set_option maxHeartbeats 2400000

theorem selected_blocks :
    ∃ (a : Y ⟶ P) (b : P ⟶ Y), IsMonHom a ∧ IsMonHom b ∧
      (∀ x, U (.ofAdd x) ≫ a = V (.ofAdd (insertSelected i x))) ∧
      (∀ x, V (.ofAdd x) ≫ b = U (.ofAdd (fun j => x (i,j)))) ∧ a ≫ b = 𝟙 Y := by
  let col (l : I × J) : Y ⟶ E :=
    if l.1 = i then u l.2 else 1
  let row (l : J) := p (i,l)
  let a : Y ⟶ P := Fan.IsLimit.lift full col
  let b : P ⟶ Y := Fan.IsLimit.lift part row
  have ins (x) : U (.ofAdd x) ≫ a = V (.ofAdd (insertSelected i x)) := by
    apply Fan.IsLimit.hom_ext full
    intro l
    have eq : a ≫ p l = col l := Fan.IsLimit.fac full col l
    change (tuple c u part (.ofAdd x) ≫ a) ≫ p l =
      tuple c p full (.ofAdd (insertSelected i x)) ≫ p l
    rw [Category.assoc,eq,coordinate]
    change _ = c (.ofAdd (insertSelected i x l))
    by_cases e : l.1 = i
    · simp [col,insertSelected,e]
      exact coordinate c u part (.ofAdd x) l.2
    simp [col,insertSelected,e,comp_one]
  have del (x) : V (.ofAdd x) ≫ b = U (.ofAdd (fun j => x (i,j))) := by
    apply Fan.IsLimit.hom_ext part
    intro l
    have eq : b ≫ u l = row l := Fan.IsLimit.fac part row l
    change (tuple c p full (.ofAdd x) ≫ b) ≫ u l =
      tuple c u part (.ofAdd (fun j => x (i,j))) ≫ u l
    rw [Category.assoc,eq,coordinate,coordinate]
    rfl
  refine ⟨a,b,SquareZero.hom_of_labels U V a _ ins,SquareZero.hom_of_labels V U b
    (AddMonoidHom.mk' (fun x j => x (i,j)) (fun _ _ => rfl)) del,
    ins,del,?_⟩
  apply LocalFrameMap.proper_ext
  intro x
  obtain ⟨y,rfl⟩ := (U).surjective x
  rw [← Category.assoc,show U y ≫ a = _ from ins y.toAdd,del,Category.comp_id]
  simp [insertSelected]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient.CurveMap

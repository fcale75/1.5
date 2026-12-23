import ACSP.FiniteSameDimension
import ACSP.FiniteGroupFlat
import ACSP.DegreeKernelLength
import ACSP.KrullDimensionLaws

/-! # The degree law including the zero cases

For equal dimensions a finite homomorphism is onto, hence flat by translation.
If a composite is finite, its first factor is finite by separatedness.
Surjectivity of the first factor makes the fibres of the second finite too.
-/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
open MonoidalCategory CartesianMonoidalCategory MonObj
open Inversion.ProjectivePair Inversion.ProjectivePair.Cech
variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
local notation "o" => IsLocalRing.closedPoint k
variable [GrpObj X] [GrpObj Y]
variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsAlgClosed k]
  [IsProper X.hom] [IsProper Y.hom] [IsProper Z.hom]
  [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
  [AlgebraicGeometry.IsIntegral Z.left]

def numericalDimension (X : Over S) : ℕ := ((Order.krullDim X.left).unbotD 0).toNat

theorem dimension_eq (X : Over S) [GrpObj X] [IsProper X.hom] :
    Order.krullDim X.left = (numericalDimension X : WithBot ℕ∞) := by
  obtain ⟨n,hn⟩ := group_dimension_nat X
  unfold numericalDimension
  rw [hn]
  simp

theorem onto (h : numericalDimension X = numericalDimension Y)
    (f : X ⟶ Y) [IsFinite f.left] : Surjective f.left :=
  finite_onto f.left (dimension_eq X) (by rw [h,dimension_eq Y])

theorem nonzero_iff (h : numericalDimension X = numericalDimension Y)
    (f : X ⟶ Y) [IsMonHom f] : degree f.left ≠ 0 ↔ IsFinite f.left := by
  refine ⟨fun e => (of_nonzero e).1,fun fin => ?_⟩
  have := onto h f
  have := group_flat f
  exact (degree_pos f.left).ne'

omit [GrpObj X] [GrpObj Y] [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]
  [AlgebraicGeometry.IsIntegral Y.left] in
theorem proper_map (f : X ⟶ Y) : IsProper f.left := by
  have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact IsProper.of_comp f.left Y.hom

theorem multiply (h : numericalDimension X = numericalDimension Y)
    (h' : numericalDimension Y = numericalDimension Z)
    (f : X ⟶ Y) [IsMonHom f] (g : Y ⟶ Z) [IsMonHom g] :
    degree (f ≫ g).left = degree f.left * degree g.left := by
  have iff : degree (f ≫ g).left ≠ 0 ↔ degree f.left ≠ 0 ∧ degree g.left ≠ 0 := by
    rw [nonzero_iff (h.trans h'),nonzero_iff h,nonzero_iff h']
    rw [Over.comp_left]
    constructor
    · intro comp
      have := proper_map g
      have fin := IsFinite.of_comp f.left g.left
      have := onto h f
      exact ⟨fin,finite_right f.left g.left⟩
    · rintro ⟨_,_⟩
      infer_instance
  by_cases e : degree (f ≫ g).left = 0
  · rw [e,eq_comm,mul_eq_zero]
    exact not_and_or.mp (mt iff.mpr (not_not.mpr e)) |>.imp not_not.mp not_not.mp
  obtain ⟨a,b⟩ := iff.mp e
  obtain ⟨_,_,_,_⟩ := of_nonzero a
  obtain ⟨_,_,_,_⟩ := of_nonzero b
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  exact tower f.left g.left

end
end ACSP.FiniteDegree

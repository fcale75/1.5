import ACSP.HurwitzEvenRanks

/-! # The relation matrix under restriction of scalars

A word applied to a pair of values uses only addition, negation and
the group action. In particular the solution space is unchanged.
-/
namespace ACSP.Hurwitz.BaseField
open Words Presentation BinaryMinor Module groupCohomology
noncomputable section

variable {k : Type} [Field k] [Algebra F k] (V : Rep.{0} k H)
    [Module F V] [IsScalarTower F k V]

def binaryAction : Representation F H V where
  toFun g := (V.ρ g).restrictScalars F
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

abbrev binary : Rep.{0} F H := Rep.of (binaryAction V)

theorem same_word (x : Gen → V) (w : FreeGroup Gen) :
    value (binary V) x w = value V x w := by
  induction w using FreeGroup.induction_on with
  | one => exact (value_one (binary V) x).trans (value_one V x).symm
  | of i => exact (value_letter (binary V) x i).trans (value_letter V x i).symm
  | inv_of i h =>
    refine (value_inv (binary V) x _).trans (Eq.trans ?_ (value_inv V x _).symm)
    exact congrArg (fun v : V => -(V.ρ (PresentedGroup.mk rels (FreeGroup.of i))⁻¹ v)) h
  | mul u v h e =>
    refine (value_mul (binary V) x u v).trans (Eq.trans ?_ (value_mul V x u v).symm)
    exact congrArg₂ (fun a b : V => V.ρ (PresentedGroup.mk rels u) b + a) h e

theorem same_stack : stack (binary V) = (stack V).restrictScalars F := by
  apply LinearMap.ext
  intro x
  funext i
  exact same_word V x (words.get i)

theorem stack_degree :
    finrank F (stack (binary V)).range = finrank F k * finrank k (stack V).range := by
  rw [same_stack,LinearMap.range_restrictScalars]
  exact (finrank_mul_finrank F k (stack V).range).symm

omit [Algebra F k] [Module F V] [IsScalarTower F k V] in
theorem matrix_stack {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    (matrix V b).rank = finrank k (stack V).range := by
  rw [matrix,Matrix.rank_eq_finrank_range_toLin _ (Pi.basis (fun _ : Row => b))
    (Pi.basis (fun _ : Gen => b)),Matrix.toLin_toMatrix]

theorem matrix_degree {n m : ℕ} (b : Basis (Fin n) k V)
    (c : Basis (Fin m) F (binary V)) :
    (matrix (binary V) c).rank = finrank F k * (matrix V b).rank := by
  rw [matrix_stack,matrix_stack,stack_degree]

end
end ACSP.Hurwitz.BaseField

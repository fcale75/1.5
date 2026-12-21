import ACSP.AxisCoordinates
import Mathlib.Topology.Algebra.Group.Units

/-!
# Extending the action on one pair to the full multiplicative group

For a line with coefficient a, conjugation by the matrix with rows
(0,-1) and (a,0) gives the required action on norm-one elements.
In particular the extension leaves the determinant unchanged.
-/
namespace ACSP.SplitUnitary
open Matrix
open scoped Matrix
noncomputable section

variable {P D : Type} [Field P] [Ring D] [StarRing D] (δ : D ≃+* Two P)
    (adj : ∀ x, δ (star x) = adjugate (δ x)) (a : Pˣ)

def turn : GL (Fin 2) P :=
  ⟨!![0,-1; a.val,0],!![0,a.inv; -1,0],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply],by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,one_apply]⟩

theorem turn_formula (U : Two P) :
    (turn a).val * U * (turn a).inv =
      diagonal ![1,a.val] * U.adjugateᵀ * diagonal ![1,a.inv] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,diagonal,vecMul,dotProduct,mul_comm]

def pairUnits : Dˣ ≃* GL (Fin 2) P :=
  (Units.mapEquiv δ.toMulEquiv).trans (MulAut.conj (turn a))

include adj in
theorem pairUnits_unitary (u : unitary D) :
    pairUnits δ a (Unitary.toUnits u) = SpecialLinearGroup.toGL (pairEquiv δ adj a u) := by
  apply Units.ext
  change (turn a).val * δ u.val * (turn a).inv = (pairEquiv δ adj a u).val
  rw [turn_formula,pair_matrix,adj]

omit [StarRing D] in
theorem pairUnits_det (u : Dˣ) : (pairUnits δ a u).val.det = (δ u.val).det := by
  have h : GeneralLinearGroup.det (pairUnits δ a u) =
      GeneralLinearGroup.det (Units.mapEquiv δ.toMulEquiv u) := by
    change GeneralLinearGroup.det ((turn a) * (Units.mapEquiv δ.toMulEquiv u) * (turn a)⁻¹) = _
    rw [map_mul,map_mul,map_inv,mul_comm (GeneralLinearGroup.det (turn a)),mul_inv_cancel_right]
  exact congrArg Units.val h

variable [TopologicalSpace P] [IsTopologicalRing P] [TopologicalSpace D]

def continuousPairUnits (c : Continuous δ) (ci : Continuous δ.symm) : Dˣ ≃ₜ* GL (Fin 2) P where
  toMulEquiv := pairUnits δ a
  continuous_toFun := by
    have cm : Continuous (Units.mapEquiv δ.toMulEquiv) :=
      Units.continuous_map (f := δ.toMonoidHom) c
    exact (continuous_const.mul cm).mul continuous_const
  continuous_invFun := by
    have cm : Continuous (Units.mapEquiv δ.symm.toMulEquiv) :=
      Units.continuous_map (f := δ.symm.toMonoidHom) ci
    exact cm.comp ((continuous_const.mul continuous_id).mul continuous_const)

end
end ACSP.SplitUnitary

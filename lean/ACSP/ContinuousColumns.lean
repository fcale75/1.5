import ACSP.ColumnFactor
import ACSP.ColumnTopology

/-! # The topology of the projection to a local column isometry -/
namespace ACSP.Cayley.Double.ColumnChange
open Matrix Hermitian Hermitian.QuaternionModel Topology
open scoped Matrix
noncomputable section
attribute [local instance] Regular.normed Regular.algebra Regular.complete Regular.conjugation
variable {F D L E : Type} [Field F] [DivisionRing D] [StarRing D] [Algebra F D]
    [NontriviallyNormedField L] [CompleteSpace L] [Ring E] [StarRing E] [Algebra L E]
    [TopologicalSpace E] [IsTopologicalRing E] [ContinuousSMul L E] [ContinuousStar E]
    {B : QuaternionModel F D} {τ : F →+* L} {d : Fˣ} {c : Lˣ} (j : ColumnChange B τ E)
    (A : QuaternionModel L E) (dc : τ d.val = c.val)

omit [IsTopologicalRing E] [ContinuousStar E] in
theorem move_continuous [IsTopologicalAddGroup E] : Continuous j.move := by
  have t : Continuous j.e := j.e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  apply continuous_pi
  intro i
  fin_cases i
  · exact t.comp (continuous_apply 2)
  · exact t.comp (continuous_apply 1)
  · exact t.comp (continuous_apply 0)

theorem column_continuous {T : Type} [TopologicalSpace T]
    (g : T → ((B.localModel τ).hermitian (localDiagonal (rowWeights d) τ)).group)
    (h : ∀ x, Continuous (fun u => (g u).val x)) :
    Continuous (fun u => j.columns A dc (g u)) := by
  apply (column_topology c).continuous_iff.mpr
  apply continuous_matrix
  intro i k
  let y : Col E := Pi.single k 1
  have eq (u : T) :
      (j.columns A dc (g u)).val.val i k = star (j.move ((g u).val (j.move.symm y)) i) := by
    have e := j.apply_columns A dc (g u) (j.move.symm y)
    rw [AddEquiv.apply_symm_apply] at e
    rw [← e]
    simp [y,rowAction,Matrix.single_vecMul]
  exact ((continuous_apply i).comp (j.move_continuous.comp (h (j.move.symm y)))).star.congr
    fun x => (eq x).symm

end
end ACSP.Cayley.Double.ColumnChange

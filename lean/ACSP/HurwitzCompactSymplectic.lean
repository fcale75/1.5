import ACSP.HurwitzProjectionRestriction
import ACSP.CompletionCriterion

/-! # The compact integral symplectic group and continuity of reduction -/
namespace ACSP.Hurwitz.Integral
open Matrix Topology Filter
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] [DecidableEq I]

local notation "J₆" => Fin 3 ⊕ Fin 3

theorem topological (p : ℕ) [Fact p.Prime] : IsTopologicalGroup (CompactSp p) where
  continuous_inv := by
    apply Continuous.subtype_mk
    exact (continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
      continuous_const

theorem compact (p : ℕ) [Fact p.Prime] : CompactSpace (CompactSp p) := by
  have : CompactSpace (Matrix J₆ J₆ ℤ_[p]) := inferInstanceAs (CompactSpace (J₆ → J₆ → ℤ_[p]))
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq ((continuous_id.matrix_mul continuous_const).matrix_mul
    continuous_id.matrix_transpose) continuous_const

theorem disconnected (p : ℕ) [Fact p.Prime] : TotallyDisconnectedSpace (CompactSp p) := by
  have : TotallyDisconnectedSpace (Matrix J₆ J₆ ℤ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (J₆ → J₆ → ℤ_[p]))
  infer_instance

theorem continuous_residue (p : ℕ) [Fact p.Prime] :
    Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  apply continuous_def.mpr
  intro s _
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨1,one_pos,?_⟩
  intro y hy
  have e : PadicInt.toZMod (y-x) = 0 := by
    rw [← RingHom.mem_ker,PadicInt.ker_toZMod]
    apply PadicInt.mem_nonunits.mpr
    rwa [Metric.mem_ball,dist_eq_norm] at hy
  rw [map_sub,sub_eq_zero] at e
  exact (show PadicInt.toZMod y ∈ s by rw [e]; exact hx)

theorem continuous_reduce (p : ℕ) [Fact p.Prime] : Continuous (reduce p) :=
  (continuous_subtype_val.matrix_map (continuous_residue p)).subtype_mk _

end
end ACSP.Hurwitz.Integral

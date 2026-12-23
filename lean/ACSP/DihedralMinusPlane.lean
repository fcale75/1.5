import ACSP.PlaneAxes
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-! # The negative eigenspace of an involution of trace difference minus four -/
namespace ACSP.Sp.RankOne
open Matrix Module
open scoped Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

def negativeSpace (r : GroupSp I K) : Submodule K (Vec I K) :=
  LinearMap.ker (Matrix.toLin' r.val + LinearMap.id)

theorem negative_iff (r : GroupSp I K) (z : Vec I K) :
    z ∈ negativeSpace r ↔ act r z = -z := by
  change act r z + z = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

theorem negative_two [CharZero K] (r : GroupSp I K)
    (sq : r * r = 1) (tr : r.val.trace - (1 : GroupSp I K).val.trace = -4) :
    finrank K (negativeSpace r) = 2 := by
  let p : Vec I K →ₗ[K] Vec I K :=
    (2:K)⁻¹ • (Matrix.toLin' (1 : GroupSp I K).val - Matrix.toLin' r.val)
  have hp (z) : p z = (2:K)⁻¹ • (z - act r z) := by
    change (2:K)⁻¹ • (act 1 z - act r z) = _
    rw [act_one]
  have proj : LinearMap.IsProj (negativeSpace r) p := by
    constructor
    · intro z
      rw [negative_iff,hp,act_smul,act_sub,← act_mul,sq,act_one,← smul_neg,neg_sub]
    intro z hz
    rw [hp,(negative_iff _ _).mp hz,sub_neg_eq_add,← two_smul K z,inv_smul_smul₀ (by norm_num)]
  have e := proj.trace
  unfold p at e
  rw [map_smul,map_sub,Matrix.trace_toLin'_eq,Matrix.trace_toLin'_eq,smul_eq_mul,
    ← neg_sub,tr] at e
  apply Nat.cast_injective (R := K)
  rw [← e]
  norm_num

end
end ACSP.Sp.RankOne

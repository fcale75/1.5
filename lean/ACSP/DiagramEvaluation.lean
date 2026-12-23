import ACSP.DiagramNegativeCoherent
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

variable {M : Finset ι → Submodule k V} (t : Action ι k V) (i : G → ι) (v : G → V)

def value (l : G × Weight ι r) : V := t.move (l.2.val + r • basis (i l.1)) (v l.1)

def evaluate (r : ℕ) : ((G × Weight ι r) →₀ k) →ₗ[k] V :=
  Finsupp.linearCombination k (value t i v)

theorem evaluate_single (l : G × Weight ι r) (c : k) :
    evaluate t i v r (Finsupp.single l c) = c • value t i v l :=
  Finsupp.linearCombination_single _ _ _

theorem equivariant (o : ι) :
    (action k G r o).Equivariant t (evaluate t i v r) := by
  intro j m x
  change evaluate t i v r (Finsupp.lmapDomain k k (translate o (step j m)) x) =
    t.move (step j m) (evaluate t i v r x)
  unfold evaluate
  apply LinearMap.congr_fun (Finsupp.lmapDomain_linearCombination _ _ _ ?_) x
  intro l
  change t.move (step j m) (t.move (l.2.val + r • basis (i l.1)) (v l.1)) =
    t.move (normalize o (step j m) + l.2.val + r • basis (i l.1)) (v l.1)
  rw [normalized o (step_sum j m),add_assoc,← Action.apply_add]

theorem at_chart (j : ι) (g : G) (r : ℕ) :
    value t i v (g,corner j r) = t.move (r • step j (i g)) (v g) := by
  change t.move (-((r:ℤ) • basis j) + r • basis (i g)) (v g) = _
  rw [natCast_zsmul,step,smul_sub,sub_eq_neg_add]

theorem at_own_chart (g : G) (r : ℕ) :
    evaluate t i v r (Finsupp.single (g,corner (i g) r) 1) = v g := by
  rw [evaluate_single,one_smul,at_chart,step,sub_self,smul_zero,Action.apply_zero]

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness

import ACSP.CanonicalWeil

/-!
# Constructing the test function and the additive character data

A bounded open subring of a proper local field is compact and open.
A character with this conductor is locally constant and nontrivial.
-/
namespace ACSP.Sp.Parameter
open Matrix Weil
noncomputable section
variable {k I P : Type} [Field k] [NontriviallyNormedField P] [CharZero P]
    [Fintype I] [DecidableEq I] {ψ : Multiplicative P →* kˣ}
    {lc : IsLocallyConstant (fun a : P => ψ (.ofAdd a))}
    {O : Subring P} {φ : Test k I P}

structure Integral (O : Subring P) : Prop where
  bounded : ∀ x ∈ O, ‖x‖ ≤ 1
  isOpen : IsOpen (O : Set P)

namespace Integral
variable (A : Integral O)
include A
omit [CharZero P]

theorem nontrivial (h : SelfDual O ψ) : ∃ t, ψ (.ofAdd t) ≠ 1 := by
  obtain ⟨t,big⟩ := NormedField.exists_lt_norm P 1
  by_contra! no
  exact big.not_ge (A.bounded t (h.detect t (fun b _ => no _)))

theorem constant (h : SelfDual O ψ) : IsLocallyConstant (fun a : P => ψ (.ofAdd a)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  filter_upwards [(A.isOpen.preimage (continuous_id.sub continuous_const)).eventually_mem
    (show a - a ∈ O by rw [sub_self]; exact O.zero_mem)] with b hb
  have eq := h.integral (b-a) hb
  rwa [ofAdd_sub,map_div,div_eq_one] at eq

variable [ProperSpace P]

theorem compact : IsCompact (O : Set P) := by
  apply (isCompact_closedBall (0:P) 1).of_isClosed_subset
    (O.toAddSubgroup.isClosed_of_isOpen A.isOpen)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact A.bounded x hx

theorem exists_ball (k I : Type) [Field k] [Fintype I] :
    ∃ φ : Test k I P, Ball O φ := by
  classical
  let S : Set (I → P) := {x | ∀ i, x i ∈ O}
  have cp : IsCompact S := isCompact_pi_infinite fun _ => A.compact
  have op : IsOpen S := by
    rw [show S = ⋂ i : I, (fun x : I → P => x i) ⁻¹' (O : Set P) by ext; simp [S]]
    exact isOpen_iInter_of_finite fun i => A.isOpen.preimage (continuous_apply i)
  let f : (I → P) → k := S.indicator (fun _ => 1)
  have l : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ S
    · filter_upwards [op.eventually_mem hx] with y hy
      simp [f,hx,hy]
    filter_upwards [cp.isClosed.isOpen_compl.eventually_mem hx] with y hy
    simp [f,hx,show y ∉ S from hy]
  have c : IsCompact (Function.support f) := by
    apply cp.of_isClosed_subset (l.isOpen_fiber 0).isClosed_compl
    exact fun x hx => by_contra fun h => hx (Set.indicator_of_notMem h _)
  exact ⟨⟨f,l,c⟩,fun _ h => Set.indicator_of_mem (s := S) h (fun _ => (1:k)),
    fun _ h => Set.indicator_of_notMem (s := S) h (fun _ => (1:k))⟩

end Integral
end
end ACSP.Sp.Parameter

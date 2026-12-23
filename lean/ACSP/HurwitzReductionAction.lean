import ACSP.HurwitzCubicOperator
import ACSP.HurwitzSummandBound

/-!
# The actual cubic eigenspaces of a congruence level

The reduction map has two factors. The first is the known cubic
character and the second is the projective finite group. No
splitting of the lattice onto the finite group is needed.
-/
namespace ACSP.Hurwitz.LevelSpace
open Module Module.End Words CubicDescent CentralRestriction FixedLine
noncomputable section
variable {k G : Type} [Field k] [Group G] {N : Subgroup H} [N.Normal]

structure Reduction (N : Subgroup H) (G : Type) [Group G] where
  p : H →* G
  onto : Function.Surjective (cubic.prod p)
  kernel : (cubic.prod p).ker = N

namespace Reduction
variable (R : Reduction N G)

omit [N.Normal] in
theorem index [Finite G] (R : Reduction N G) : N.FiniteIndex := by
  rw [← R.kernel]
  infer_instance

def full (k : Type) [Field k] : C₃ × G →* Space k N ≃ₗ[k] Space k N :=
  descend k (cubic.prod R.p) R.onto R.kernel.le

theorem full_apply (g : H) : R.full k (cubic g,R.p g) = action k N g :=
  descend_apply (cubic.prod R.p) R.onto R.kernel.le g

abbrev piece (t : k) := part (R.full k) t

abbrev onPiece (t : k) := remaining (R.full k) t

def asFunction (t : k) : R.piece t →ₗ[k] N → k where
  toFun f n := f.val (.ofMul n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem function_injective (t : k) : Function.Injective (R.asFunction t) := by
  intro f h e
  exact Subtype.ext (AddMonoidHom.ext fun n => congrFun e n.toMul)

theorem onPiece_apply (t : k) (g : H) (f : R.piece t) (n : N) :
    R.asFunction t (R.onPiece t (R.p g) f) (conjugate N g n) =
      t^(cubic g).toAdd.val * R.asFunction t f n := by
  change (remaining (R.full k) t (R.p g) f).val (.ofMul (conjugate N g n)) = _
  rw [remaining_apply (R.full k) t (cubic g),R.full_apply]
  change t^(cubic g).toAdd.val * action k N g f.val (.ofMul (conjugate N g n)) = _
  rw [action_apply]
  rfl

omit [N.Normal] in
theorem mem (R : Reduction N G) (g : H) :
    g ∈ N ↔ cubic g = 1 ∧ R.p g = 1 := by
  conv_lhs => rw [← R.kernel,MonoidHom.mem_ker]
  exact Prod.ext_iff

omit [N.Normal] in
theorem lift_unit (R : Reduction N G) :
    ∃ s : H, cubic s = unit ∧ R.p s = 1 ∧ ∀ g, s*g*s⁻¹*g⁻¹ ∈ N := by
  obtain ⟨s,hs⟩ := R.onto (unit,1)
  have a : cubic s = unit := congrArg Prod.fst hs
  have b : R.p s = 1 := congrArg Prod.snd hs
  refine ⟨s,a,b,fun g => (R.mem _).mpr ⟨?_,?_⟩⟩
  · simp [map_mul,mul_right_comm (cubic s) (cubic g)]
  simp [b]

omit [N.Normal] in
theorem level (R : Reduction N G) : N ≤ cubic.ker :=
  fun g h => MonoidHom.mem_ker.mpr ((R.mem g).mp h).1

end Reduction

end
end ACSP.Hurwitz.LevelSpace

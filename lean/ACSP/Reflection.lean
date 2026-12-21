import ACSP.Adjustment

/-!
# Producing a commutator detected by a character

For a lift f of a class moved by the reflection s, the difference
f - s⁻¹f cannot be fixed by t. Evaluating it at c gives f([c,s]).
This works when s and t commute only after adelic projection.
-/
namespace ACSP.Detection
open Kernel Topology
open scoped commutatorElement
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous

variable {E A k : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group A] [Field k] {p : E →* A}

def reflected (s : E) (c : p.ker) : p.ker := c * (conjugate s c)⁻¹

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem reflected_val (s : E) (c : p.ker) : (reflected s c).val = ⁅c.val,s⁆ := by
  change c.val * (s*c.val*s⁻¹)⁻¹ = _
  rw [commutatorElement_def]
  group

theorem value_difference (s : E) (f : V p.ker k) (c : p.ker) :
    (f - onV E p.ker k s⁻¹ f).val c = f.val (reflected s c) := by
  change f.val c - (onV E p.ker k s⁻¹ f).val c = f.val (c * (conjugate s c)⁻¹)
  rw [f.property.1,at_inv,onV_apply,inv_inv,sub_eq_add_neg]
  rfl

omit [IsTopologicalGroup E] in
theorem interchange {s t : E} (comm : Commute (p t) (p s))
    (f : V p.ker k) (c : p.ker) :
    f.val (reflected s (conjugate t c)) = f.val (conjugate t (reflected s c)) := by
  have mul (x y : p.ker) : conjugate t (x*y) = conjugate t x * conjugate t y := by
    apply Subtype.ext
    change t * (x.val*y.val) * t⁻¹ = (t*x.val*t⁻¹)*(t*y.val*t⁻¹)
    group
  have inv (x : p.ker) : conjugate t x⁻¹ = (conjugate t x)⁻¹ := by
    apply Subtype.ext
    change t*x.val⁻¹*t⁻¹ = (t*x.val*t⁻¹)⁻¹
    group
  have comp (a b : E) : conjugate a (conjugate b c) = conjugate (a*b) c := by
    apply Subtype.ext
    change a*(b*c.val*b⁻¹)*a⁻¹ = (a*b)*c.val*(a*b)⁻¹
    group
  have eq : p (s*t) = p (t*s) := by rw [map_mul,map_mul,comm.eq]
  unfold reflected
  rw [mul,inv,f.property.1,f.property.1,at_inv,at_inv,comp,comp,same_value f eq]

/-- The witness in the displayed difference in Proposition 4.1. -/
theorem witness (f : V p.ker k) (s t : E) (comm : Commute (p t) (p s))
    (moves : onX E p.ker k s ((invariants E p.ker k).mkQ f) ≠
      (invariants E p.ker k).mkQ f)
    (torus : ∀ x : X E p.ker k, onX E p.ker k t x = x → x = 0) :
    ∃ c : p.ker, f.val (conjugate t (reflected s c)) ≠ f.val (reflected s c) := by
  by_contra! same
  let y := f - onV E p.ker k s⁻¹ f
  have eq : onV E p.ker k t⁻¹ y = y := by
    apply Subtype.ext
    funext c
    rw [onV_apply,inv_inv]
    change y.val (conjugate t c) = y.val c
    rw [value_difference,value_difference,interchange comm,same]
  have ty : onV E p.ker k t y = y := by
    calc
      _ = onV E p.ker k t (onV E p.ker k t⁻¹ y) := by rw [eq]
      _ = _ := by rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
  have zero := torus ((invariants E p.ker k).mkQ y) (by rw [onX_apply,ty])
  unfold y at zero
  rw [map_sub,sub_eq_zero,← onX_apply] at zero
  apply moves
  exact calc
    _ = onX E p.ker k s (onX E p.ker k s⁻¹ ((invariants E p.ker k).mkQ f)) :=
      congrArg (onX E p.ker k s) zero
    _ = _ := by rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl

end ACSP.Detection

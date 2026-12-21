import ACSP.FiniteActionDescent

/-! # Finite orbits of characters of a normal subgroup -/
namespace ACSP.Arithmetic
open Topology Kernel
noncomputable section

variable {E G : Type} [Group E] [Group G]
    [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace G]
    (π : E →* G) (onto : Function.Surjective π) (op : IsOpenMap π)
    (trivial : ∀ {B : Type} [Group B] [Finite B] (f : G →* B),
      IsClosed (f.ker : Set G) → ∀ x, f x = 1)
    (perf : Dense (commutator E : Set E))

variable {D k : Type} [Group D] [TopologicalSpace D] [CompactSpace D] [Field k]
    [MulDistribMulAction E D] [ContinuousSMul E D]

include onto op trivial perf in
theorem finite_orbit_fixed (x : V D k)
    (ab : ∀ a b : π.ker, ∀ f : V D k,
      onV E D k a.val (onV E D k b.val f) = onV E D k b.val (onV E D k a.val f))
    (fin : (Set.range (fun a => onV E D k a x)).Finite) (g : E) :
    onV E D k g x = x := by
  let ρ := onV E D k
  let S := Set.range (fun a => ρ a x)
  have : Finite S := fin
  have mem (a : E) (y : S) : ρ a y.val ∈ S := by
    obtain ⟨b,hb⟩ := y.property
    exact ⟨a*b,by change ρ (a*b) x = _; rw [map_mul,LinearEquiv.mul_apply,← hb]⟩
  let μ : E →* Equiv.Perm S := {
    toFun a := {
      toFun y := ⟨_,mem a y⟩
      invFun y := ⟨_,mem a⁻¹ y⟩
      left_inv y := Subtype.ext (show ρ a⁻¹ (ρ a y.val) = y.val by
        rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl)
      right_inv y := Subtype.ext (show ρ a (ρ a⁻¹ y.val) = y.val by
        rw [← LinearEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl) }
    map_one' := Equiv.ext fun y => Subtype.ext (show ρ 1 y.val = y.val by rw [map_one]; rfl)
    map_mul' a b := Equiv.ext fun y => Subtype.ext
      (show ρ (a*b) y.val = ρ a (ρ b y.val) by rw [map_mul]; rfl) }
  have comm (a b : π.ker) : μ a.val * μ b.val = μ b.val * μ a.val :=
    Equiv.ext fun y => Subtype.ext (ab a b y.val)
  have opμ : IsOpen (μ.ker : Set E) := by
    have e : (μ.ker : Set E) = ⋂ y : S, {a | ρ a y.val = y.val} := by
      ext a
      rw [Set.mem_iInter]
      exact ⟨fun h y => congrArg Subtype.val (Equiv.congr_fun (MonoidHom.mem_ker.mp h) y),
        fun h => MonoidHom.mem_ker.mpr (Equiv.ext fun y => Subtype.ext (h y))⟩
    rw [e]
    exact isOpen_iInter_of_finite fun y => (smooth_V y.val).isOpen_fiber _
  have hx : x ∈ S := ⟨1,by change ρ 1 x = x; rw [map_one]; rfl⟩
  have eq := finite_action_descent π onto op trivial perf μ opμ comm g
  exact congrArg Subtype.val (Equiv.congr_fun eq ⟨x,hx⟩)

end
end ACSP.Arithmetic

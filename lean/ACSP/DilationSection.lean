import ACSP.DilationLift
import ACSP.CircleExtension

/-! # Equivariance and measurability of the canonical lift -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

namespace Dilation
variable {V : Type} [AddCommGroup V] {u : V → G} {d : G} (a : Dilation u d)
    (K : Type) [Field K] [CharZero K] [Module K V]
    {p : E →* G} (cen : p.ker ≤ Subgroup.center E) {s : G → E}
    (sec : ∀ z, p (s z) = z)

include a cen sec in
theorem lifted {D : E} (hd : p D = d) : Dilation (lift K u d s) D := by
  refine ⟨a.lift_add K cen sec,fun x => ?_⟩
  let v := lift K u d s
  have power (z : V) : v ((4:ℕ) • z) = (v z)^4 := by
    have h := a.lift_add K cen sec
    change ∀ x y, v (x+y) = v x * v y at h
    rw [show (4:ℕ) • z = z+z+z+z by
      rw [show (4:ℕ) = 1+1+1+1 from rfl,add_smul,add_smul,add_smul,one_smul],
      h,h,h,show v z ^ 4 = v z * v z * v z * v z by simp [pow_succ]]
  change D * v x * D⁻¹ = (v x)^4
  rw [← power]
  unfold v
  rw [lift,conjugate_commutatorElement]
  apply Eq.symm
  apply lift_eq K cen _ _ _ sec
  · rw [map_mul,map_mul,map_inv,sec,hd,mul_inv_cancel_right]
  rw [map_mul,map_mul,map_inv,sec,hd,a.scale,← a.power,smul_comm]

omit [Group G] [CharZero K] in
theorem measurable [MeasurableSpace G] [MeasurableSpace E] [MeasurableMul₂ E] [MeasurableInv E]
    [MeasurableSpace V] (ms : Measurable s) (mu : Measurable u)
    (m : Measurable (fun x : V => (3:K)⁻¹ • x)) (d : G) :
    Measurable (lift K u d s) := by
  have h := ms.comp (mu.comp m)
  unfold lift
  simp only [commutatorElement_def]
  exact ((measurable_const.mul h).mul measurable_const).mul h.inv

theorem of_section (σ : G →* E)
    (a : Dilation u d) : Dilation (σ ∘ u) (σ d) := by
  refine ⟨fun x y => by simp [a.add],fun x => ?_⟩
  simp only [Function.comp_apply,← map_inv,← map_mul,a.scale,map_pow]

end Dilation

end
end ACSP.Kernel


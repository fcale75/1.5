import ACSP.DilatedSubgroup

/-! # The canonical lift given by a commutator -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

namespace Dilation
variable {V : Type} [AddCommGroup V] {u : V → G} {d : G} (a : Dilation u d)
    (K : Type) [Field K] [CharZero K] [Module K V]
    {p : E →* G} (cen : p.ker ≤ Subgroup.center E) {s : G → E}
    (sec : ∀ z, p (s z) = z)

/-- On the base group the commutator multiplies the parameter by three. -/
def lift (u : V → G) (d : G) (s : G → E) (x : V) : E :=
  ⁅s d,s (u ((3:K)⁻¹ • x))⁆

include a sec in
theorem projects (x : V) : p (lift K u d s x) = u x := by
  unfold lift
  rw [map_commutatorElement,sec,sec,commutatorElement_def,a.scale,pow_succ,
    mul_inv_cancel_right,← a.power]
  exact congrArg u (divide K x (by decide : (3:ℕ) ≠ 0))

include a cen sec in
theorem lift_add (x y : V) :
    lift K u d s (x+y) = lift K u d s x * lift K u d s y := by
  let b := (3:K)⁻¹ • x
  let c := (3:K)⁻¹ • y
  have comm : Commute (s (u b)) (lift K u d s y) :=
    a.lifts_commute K cen sec (sec _) (a.projects K sec y)
  have h : p (s (u ((3:K)⁻¹ • (x+y)))) = p (s (u b) * s (u c)) := by
    rw [map_mul,sec,sec,sec,smul_add,a.add]
  unfold lift at *
  rw [commutator_lifts cen (rfl : p (s d) = p (s d)) h,
    commutatorElement_mul_right_eq_mul_conj,mul_assoc _ (s (u b)),comm.eq,
    ← mul_assoc,mul_inv_cancel_right]

omit [CharZero K] in
include cen in
theorem lift_eq (x : V) {D X : E} (hd : p D = d) (hx : p X = u ((3:K)⁻¹ • x))
    (sec : ∀ z, p (s z) = z) : lift K u d s x = ⁅D,X⁆ :=
  commutator_lifts cen ((sec d).trans hd.symm) ((sec _).trans hx.symm)

omit [CharZero K] in
include cen sec in
theorem natural {W : Type} [AddCommGroup W] [Module K W] {w : W → G} {e : G}
    (T : V →ₗ[K] W) (g : E)
    (hd : p g * d * (p g)⁻¹ = e)
    (hu : ∀ z, p g * u z * (p g)⁻¹ = w (T z)) (x : V) :
    g * lift K u d s x * g⁻¹ = lift K w e s (T x) := by
  rw [lift,conjugate_commutatorElement]
  apply Eq.symm
  apply lift_eq K cen _ _ _ sec
  · rw [map_mul,map_mul,map_inv,sec,hd]
  rw [map_mul,map_mul,map_inv,sec,hu,map_smul]

include cen sec in
theorem unique {D : E} (hd : p D = d) (v : V → E) (projects : ∀ x, p (v x) = u x)
    (hv : Dilation v D) (x : V) : lift K u d s x = v x := by
  rw [lift_eq K cen x hd (projects _) sec,commutatorElement_def,hv.scale,
    pow_succ,mul_inv_cancel_right,← hv.power]
  exact congrArg v (divide K x (by decide : (3:ℕ) ≠ 0))

end Dilation

end
end ACSP.Kernel


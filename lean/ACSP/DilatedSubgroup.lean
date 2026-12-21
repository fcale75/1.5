import ACSP.CentralCommutators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum

/-! # The inverse image of a dilated vector group is abelian -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

variable {V : Type} [AddCommGroup V]

structure Dilation (u : V → G) (d : G) : Prop where
  add : ∀ x y, u (x+y) = u x * u y
  scale : ∀ x, d * u x * d⁻¹ = (u x)^4

namespace Dilation
variable {u : V → G} {d : G} (a : Dilation u d)

include a in
theorem power (x : V) (n : ℕ) : u (n • x) = (u x)^n := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero]
    exact mul_left_cancel (a := u 0) (by rw [← a.add,add_zero,mul_one])
  | succ n ih => rw [succ_nsmul,a.add,ih,pow_succ]

variable (K : Type) [Field K] [CharZero K] [Module K V]

theorem divide (x : V) {n : ℕ} (hn : n ≠ 0) :
    n • ((n : K)⁻¹ • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul K,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

variable {p : E →* G} (cen : p.ker ≤ Subgroup.center E) {s : G → E}
    (sec : ∀ z, p (s z) = z)

include a cen sec K in
theorem lifts_commute {x y : V} {X Y : E} (hx : p X = u x) (hy : p Y = u y) :
    Commute X Y := by
  let z := (15:K)⁻¹ • x
  let Z := s (u z)
  have hZ : p Z = u z := sec _
  have c : Commute (p Z) (p Y) := by
    rw [hZ,hy]
    exact show u z * u y = u y * u z by rw [← a.add,← a.add,add_comm]
  have power : ⁅Z,Y⁆^15 = 1 := fourth_commutator cen (d := s d) c
    (by rw [sec,hZ,a.scale]) (by rw [sec,hy,a.scale])
  have proj : p (Z^15) = p X := by
    rw [map_pow,hZ,← a.power,hx]
    exact congrArg u (divide K x (by decide : (15:ℕ) ≠ 0))
  rw [(central_commutator cen c Z).commutatorElement_pow_left,
    commutator_lifts cen proj (rfl : p Y = p Y),commutatorElement_eq_one_iff_commute] at power
  exact power

end Dilation

end
end ACSP.Kernel


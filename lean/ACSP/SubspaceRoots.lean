import ACSP.InvariantInverse

/-!
# Uniform power roots in a varying associative subalgebra

The ambient multiplication need not be associative. In particular
the same neighborhood works for matrices over every quaternion
subalgebra of a given octonion algebra.
-/
namespace ACSP.LocalPower
open Filter Topology Set
noncomputable section

structure Product (K E : Type*) [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] where
  one : E
  mul : E →L[K] E →L[K] E
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

namespace Product
variable {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] (P : Product K E)

def pow (x : E) : ℕ → E
  | 0 => P.one
  | m + 1 => P.mul (pow x m) x

theorem one_pow (m : ℕ) : P.pow P.one m = P.one := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow,ih,P.one_mul]

theorem derivative (m : ℕ) :
    HasStrictFDerivAt (fun x => P.pow x m) ((m : K) • ContinuousLinearMap.id K E) P.one := by
  induction m with
  | zero =>
    rw [Nat.cast_zero,zero_smul]
    exact hasStrictFDerivAt_const _ _
  | succ m ih =>
    refine (P.mul.hasStrictFDerivAt_of_bilinear ih (hasStrictFDerivAt_id P.one)).congr_fderiv ?_
    ext x
    change P.mul (P.pow P.one m) x + P.mul ((m : K) • x) P.one = (↑(m+1) : K) • x
    rw [one_pow,P.one_mul,P.mul_one,Nat.cast_succ,add_smul,one_smul,add_comm]

variable [CharZero K] [CompleteSpace E] {m : ℕ}

theorem unique (hm : 0 < m) :
    ∃ U ∈ 𝓝 P.one, InjOn (fun x => P.pow x m) U := by
  let c := Units.mk0 (m : K) (Nat.cast_ne_zero.mpr hm.ne')
  let L := c • ContinuousLinearEquiv.refl K E
  have d : HasStrictFDerivAt (fun x => P.pow x m) L.toContinuousLinearMap P.one :=
    P.derivative m
  let e := d.toOpenPartialHomeomorph _
  exact ⟨e.source,e.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source,e.injOn⟩

theorem root (hm : 0 < m) {U : Set E} (hU : U ∈ 𝓝 P.one) :
    ∀ᶠ x in 𝓝 P.one, ∀ S : Submodule K E, IsClosed (S : Set E) → P.one ∈ S → x ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, P.mul a b ∈ S) → ∃ y ∈ U, y ∈ S ∧ P.pow y m = x := by
  filter_upwards [uniform_inverse (Nat.cast_ne_zero.mpr hm.ne') (P.one_pow m)
    (P.derivative m) hU] with x hx
  intro S cl e hs mul
  apply hx S cl e hs
  intro y hy
  change P.pow y m ∈ S
  clear hx hm
  induction m with
  | zero => exact e
  | succ m ih => exact mul _ ih _ hy

end Product
end
end ACSP.LocalPower

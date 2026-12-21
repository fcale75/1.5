import ACSP.OddDivision
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Odd periods for a principal norm-one unit

The ring R may be noncommutative, as for a local quaternion order.
All that is used about its ideal I is that it contains an odd integer
and that powers of I give neighborhoods of the identity on the units.
-/
namespace ACSP.OddDivision

variable {R : Type*} [Ring R] {I : Ideal R} {p : ℕ}

/-- The geometric sum of p terms belongs to I when x is 1 modulo I. -/
theorem geometric {x : R} (hx : x - 1 ∈ I) (hp : (p : R) ∈ I) :
    (∑ i ∈ Finset.range p, x^i) ∈ I := by
  have diff : (∑ i ∈ Finset.range p, (x^i - 1)) ∈ I := by
    apply Submodule.sum_mem
    intro i _
    rw [← geom_sum_mul]
    exact I.mul_mem_left _ hx
  rw [Finset.sum_sub_distrib] at diff
  have h : (∑ _i ∈ Finset.range p, (1 : R)) ∈ I := by simpa using hp
  simpa only [sub_add_cancel] using I.add_mem diff h

theorem deeper {x : R} (hx : x - 1 ∈ I) (hp : (p : R) ∈ I) (n : ℕ) :
    x ^ (p^n) - 1 ∈ I^(n+1) := by
  induction n with
  | zero => simpa [Submodule.pow_one] using hx
  | succ n ih =>
    have h := geometric (Ideal.pow_le_self (Nat.succ_ne_zero n) ih) hp
    rw [pow_succ p,pow_mul,← mul_geom_sum,Submodule.pow_succ I]
    exact Ideal.mul_mem_mul ih h

/-- T may include all the other places. The subgroup D at the chosen
place maps to the order by value and into T by the factor inclusion. -/
theorem period_of_order {T D X : Type*} [Group D] [Group T] [TopologicalSpace T]
    (value : D →* R) (j : D →* T) (d : D) (hd : value d - 1 ∈ I)
    (hp : (p : R) ∈ I) (odd : Odd p)
    (basis : ∀ U : Set T, IsOpen U → 1 ∈ U → ∃ n : ℕ,
      ∀ v, value v - 1 ∈ I^(n+1) → j v ∈ U)
    {f : T → X} (lc : IsLocallyConstant f) :
    ∃ m : ℕ, Odd m ∧ f ((j d)^m) = f 1 := by
  obtain ⟨n,openLevel⟩ := basis _ (lc.isOpen_fiber (f 1)) rfl
  refine ⟨p^n,odd.pow,?_⟩
  rw [← map_pow]
  exact openLevel _ (by rw [map_pow]; exact deeper hd hp n)

end ACSP.OddDivision

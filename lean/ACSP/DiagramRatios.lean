import ACSP.DiagramGenerators
import Mathlib.Algebra.Algebra.Bilinear

namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [DecidableEq ι] [Fintype ι]
    (u : ι → K) (ne : ∀ i, u i ≠ 0)

def laurent (a : ι → ℤ) := ∏ i, u i ^ a i

omit [DecidableEq ι] in
include ne in
theorem laurent_add (a b : ι → ℤ) : laurent u (a+b) = laurent u a * laurent u b := by
  unfold laurent
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ne i) _ _

theorem laurent_basis (i : ι) : laurent u (basis i) = u i := by
  unfold laurent
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [basis]
  · intro j _ ne
    simp [basis,ne]

include ne in
theorem laurent_step (i j : ι) : laurent u (step i j) = u j / u i := by
  apply (eq_div_iff (ne i)).mpr
  rw [← laurent_basis u i,← laurent_add u ne,step,sub_add_cancel,laurent_basis]

def ratios (k : Type) [Field k] [Algebra k K] (ne : ∀ i, u i ≠ 0) : Action ι k K where
  move a := Algebra.lmul k K (laurent u a)
  zero := by rw [show laurent u 0 = 1 from by simp [laurent],map_one]
  add a b := by rw [laurent_add u ne,map_mul]

include ne in
theorem ratios_apply (i j : ι) (x : K) :
    (ratios u k ne).chart i j x = (u j / u i) * x := by
  change laurent u (step i j) * x = _
  rw [laurent_step u ne]

include ne in
theorem ratios_power (i j : ι) (x : K) (n : ℕ) :
    (ratios u k ne).move (n • step i j) x = (u j / u i)^n * x := by
  induction n with
  | zero => rw [zero_smul,Action.apply_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [succ_nsmul,add_comm,Action.apply_add,ih,pow_succ',mul_assoc]
    exact ratios_apply u ne i j _

end
end ACSP.Polarization.Finiteness.Diagram

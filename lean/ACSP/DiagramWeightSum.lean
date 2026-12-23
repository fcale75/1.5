import ACSP.DiagramLocalization

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable {M : Finset ι → Submodule k V} {N : Finset ι → Submodule k W}

variable [Fintype ι]

theorem basis_sum (i : ι) : ∑ j, basis i j = 1 := by
  simp [basis,Pi.single_apply]

theorem step_sum (i j : ι) : ∑ l, step i j l = 0 := by
  simp [step,Finset.sum_sub_distrib,basis_sum]

theorem sum_expand (a : ι → ℤ) : ∑ j, a j • basis j = a := by
  funext i
  simp [Finset.sum_apply,basis,Pi.single_apply]

theorem expand (a : ι → ℤ) (i : ι) (nonneg : ∀ j, j ≠ i → 0 ≤ a j) :
    a - (∑ j, a j) • basis i = ∑ j, (a j).toNat • step i j := by
  have eq : ∑ j, a j • step i j = a - (∑ j, a j) • basis i := by
    simp only [step,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_expand]
  rw [← eq]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = i
  · simp [h,step]
  · rw [← natCast_zsmul (step i j) (a j).toNat, Int.toNat_of_nonneg (nonneg j h)]

namespace Action
variable {t : Action ι k V}

theorem Stable.weights (h : t.Stable M) {J : Finset ι} {i : ι} (hi : i ∈ J)
    {x : V} (hx : x ∈ M J) (a : ι → ℤ) (nonneg : ∀ j, j ≠ i → 0 ≤ a j) :
    t.move (a - (∑ j, a j) • basis i) x ∈ M J := by
  rw [expand a i nonneg]
  suffices aux : ∀ I : Finset ι, t.move (∑ j ∈ I, (a j).toNat • step i j) x ∈ M J from aux _
  intro I
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,apply_zero] using hx
  | @insert j I m ih =>
    rw [Finset.sum_insert m,apply_add]
    exact h.iterate hi j ih _

end Action

end Diagram
end
end ACSP.Polarization.Finiteness

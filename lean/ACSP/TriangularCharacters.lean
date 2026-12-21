import ACSP.OddKernel
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Topology.Compactness.Compact

/-! # Independent prime-field characters from a tower of classes -/
namespace ACSP.OddTower
open Kernel
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section
variable {G C : Type} [Group G] [Group C] [TopologicalSpace C]
    {ℓ : ℕ} [Fact ℓ.Prime]

theorem prefix_values (χ : ℕ → V C (ZMod ℓ)) (c : ℕ → C)
    (diag : ∀ n, (χ n).val (c n) = 1)
    (low : ∀ i j, i < j → (χ j).val (c i) = 0)
    (n : ℕ) (a : ℕ → ZMod ℓ) :
    ∃ x : C, (∀ i < n, (χ i).val x = a i) ∧ ∀ i ≥ n, (χ i).val x = 0 := by
  induction n generalizing a with
  | zero => exact ⟨1,by simp,fun i _ => at_one _⟩
  | succ n ih =>
    have power (i m : ℕ) : (χ i).val ((c n)^m) = (m : ZMod ℓ) * (χ i).val (c n) := by
      induction m with
      | zero => simp [at_one]
      | succ m hm => rw [pow_succ,(χ i).property.1,hm,Nat.cast_succ,add_mul,one_mul]
    let y := (c n) ^ (a n).val
    obtain ⟨x,hx,hz⟩ := ih (fun i => a i - (χ i).val y)
    refine ⟨x*y,?_,?_⟩
    · intro i hi
      rw [(χ i).property.1]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · rw [hx i h,sub_add_cancel]
      · rw [hz _ le_rfl,zero_add]
        unfold y
        rw [power,diag,mul_one,ZMod.natCast_zmod_val]
    intro i hi
    unfold y
    rw [(χ i).property.1,hz i (by omega),power,low n i (by omega),mul_zero,zero_add]

theorem all_values [CompactSpace C] (χ : ℕ → V C (ZMod ℓ)) (c : ℕ → C)
    (diag : ∀ n, (χ n).val (c n) = 1)
    (low : ∀ i j, i < j → (χ j).val (c i) = 0) :
    Function.Surjective (fun x : C => fun i => (χ i).val x) := by
  intro a
  let t := fun i => {x | (χ i).val x = a i}
  have cl : ∀ i, IsClosed (t i) := fun i => (χ i).property.2.isClosed_fiber _
  have h (s : Finset ℕ) : (Set.univ ∩ ⋂ i ∈ s, t i).Nonempty := by
    obtain ⟨x,hx,_⟩ := prefix_values χ c diag low (s.sup id + 1) a
    exact ⟨x,Set.mem_univ _,Set.mem_iInter₂.mpr fun i hi =>
      hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  obtain ⟨x,_,hx⟩ := isCompact_univ.inter_iInter_nonempty t cl h
  exact ⟨x,funext fun i => Set.mem_iInter.mp hx i⟩

end
end ACSP.OddTower


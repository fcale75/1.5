import ACSP.DiagramFreeFinite
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

abbrev Weight (ι : Type) [Fintype ι] (r : ℕ) :=
  {a : ι → ℤ // ∑ i, a i = -(r : ℤ)}

def negative (l : G × Weight ι r) : Set ι := {i | l.2.val i < 0}

omit [DecidableEq ι] in
theorem weight_lower (a : Weight ι r) (h : ∀ i, a.val i ≤ 0) (i : ι) :
    -(r : ℤ) ≤ a.val i := by
  classical
  refine a.property.symm.le.trans ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  exact add_le_of_nonpos_left (Finset.sum_nonpos fun j _ => h j)

omit [DecidableEq ι] in
theorem exceptions [Finite G] (r : ℕ) :
    {l : G × Weight ι r | ∀ i, l.2.val i ≤ 0}.Finite := by
  classical
  have s := Set.finite_Icc (fun _ : ι => -(r:ℤ)) (fun _ => (0:ℤ))
  have t := s.preimage (f := fun a : Weight ι r => a.val) Subtype.val_injective.injOn
  exact ((Set.finite_univ (α := G)).prod t).subset fun l h =>
    ⟨trivial,weight_lower l.2 h,h⟩

theorem negative_twists [CharP k 2] [Finite G] (hr : 0 < r) (n : ℕ) :
    small (monomials (negative (G := G) (ι := ι) (r := r)) k) n := by
  apply free_finite _ (exceptions (G := G) (ι := ι) r).toFinset
  intro l h
  constructor
  · by_contra a
    have pos (i : ι) : 0 ≤ l.2.val i := le_of_not_gt (fun hi => a ⟨i,hi⟩)
    have := Finset.sum_nonneg (s := Finset.univ) (fun i _ => pos i)
    rw [l.2.property] at this
    omega
  · rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact ⟨i,fun neg => hi (le_of_lt neg)⟩

end Diagram
end
end ACSP.Polarization.Finiteness

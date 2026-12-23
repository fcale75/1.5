import ACSP.DiagramNegativeLocal

namespace ACSP.Polarization.Finiteness
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W]
variable {ι : Type} [DecidableEq ι]
namespace Diagram

variable [Fintype ι] {G : Type} {r : ℕ}

namespace Twist

def corner (i : ι) (r : ℕ) : Weight ι r :=
  ⟨-((r:ℤ) • basis i),by
    simp only [Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_neg_distrib,
      ← Finset.mul_sum,basis_sum,mul_one]⟩

theorem corner_subset (i : ι) (g : G) (r : ℕ) : negative (g,corner i r) ⊆ ({i} : Finset ι) := by
  intro j h
  by_contra a
  have ne : j ≠ i := fun e => a (Finset.mem_singleton.mpr e)
  change (corner i r).val j < 0 at h
  simp [corner,basis,ne] at h

omit [DecidableEq ι] in
theorem nonnegative (i : ι) (l : G × Weight ι r)
    (h : negative l ⊆ ({i} : Finset ι)) (j : ι) (ne : j ≠ i) :
    0 ≤ l.2.val j := le_of_not_gt fun neg => ne (Finset.mem_singleton.mp (h neg))

theorem from_corner (i o : ι) (l : G × Weight ι r) :
    translate o (l.2.val - (∑ j, l.2.val j) • basis i) (l.1,corner i r) = l := by
  let a := l.2.val
  have s : ∑ j, (a - (∑ z, a z) • basis i) j = 0 := normalize_sum i a
  refine Prod.ext rfl (Subtype.ext ?_)
  change normalize o (a - (∑ j, a j) • basis i) + -((r:ℤ) • basis i) = a
  rw [normalized o s,show ∑ j, a j = -(r:ℤ) from l.2.property,neg_smul,sub_add_cancel]

theorem invariant_weights {t : Action ι k V} {N : Submodule k V} {i : ι}
    (h : Operators.invariantSpace (t.chart i) N) {x : V} (hx : x ∈ N)
    (a : ι → ℤ) (nonneg : ∀ j, j ≠ i → 0 ≤ a j) :
    t.move (a - (∑ j, a j) • basis i) x ∈ N := by
  let P := fun J : Finset ι => if J = {i} then N else ⊤
  have hs : t.Stable P := by
    intro J j hj
    by_cases e : J = {i}
    · subst J
      obtain rfl := Finset.mem_singleton.mp hj
      simpa [P] using h
    · intro z y _
      simp [P,e]
  have h' : x ∈ P {i} := by simpa [P] using hx
  simpa [P] using hs.weights (Finset.mem_singleton_self _) h' a nonneg

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness

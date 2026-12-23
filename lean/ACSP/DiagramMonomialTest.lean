import ACSP.DiagramTranslate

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

omit [DecidableEq ι] [Fintype ι] in
theorem test {L : Type} {D : L → Set ι} {J : Finset ι} {x : L →₀ k}
    (hx : x ∈ monomials D k J) (f : (L →₀ k) →ₗ[k] V) (N : Submodule k V)
    (h : ∀ l ∈ x.support, D l ⊆ J → f (Finsupp.single l (x l)) ∈ N) :
    f x ∈ N := by
  have e : ∑ l ∈ x.support, Finsupp.single l (x l) = x := Finsupp.sum_single x
  have m : f (∑ l ∈ x.support, Finsupp.single l (x l)) ∈ N := by
    rw [map_sum]
    exact N.sum_mem fun l hl => h l hl (hx l (Finsupp.mem_support_iff.mp hl))
  rw [e] at m
  exact m

theorem shift_subset {J : Finset ι} {i : ι} (hi : i ∈ J) (j o : ι) (n : ℕ)
    (l : G × Weight ι r) (h : ∀ z, z ∉ J → 0 ≤ l.2.val z + if z = j then (n:ℤ) else (0:ℤ)) :
    negative (translate o (n • step i j) l) ⊆ J := by
  have s : ∑ z, (n • step i j) z = 0 := by
    simp only [Pi.smul_apply,← Finset.smul_sum,step_sum,smul_zero]
  intro z hz
  by_contra a
  have ne : z ≠ i := fun e => a (e.symm ▸ hi)
  have u := h z a
  change (normalize o (n • step i j) + l.2.val) z < 0 at hz
  rw [normalized o s] at hz
  by_cases b : z = j
  · subst j
    simp [step,basis,ne] at hz u
    omega
  · simp [step,basis,ne,b] at hz u
    omega

end Twist
end Diagram
end
end ACSP.Polarization.Finiteness

import ACSP.DiagramRatios

namespace ACSP.Polarization.Finiteness.Diagram
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] [DecidableEq ι] [Fintype ι]
    (u : ι → K) (ne : ∀ i, u i ≠ 0)

include ne in
theorem ratio_algebra (i : ι) (N : Submodule k K)
    (stable : Operators.invariantSpace ((ratios u k ne).chart i) N)
    (b : K) (hb : b ∈ Algebra.adjoin k (Set.range (fun j => u j / u i))) :
    ∀ x ∈ N, b * x ∈ N := by
  induction hb using Algebra.adjoin_induction with
  | mem b m =>
    obtain ⟨j,rfl⟩ := m
    intro x hx
    rw [← ratios_apply u ne (k := k)]
    exact stable j _ hx
  | algebraMap c =>
    intro x hx
    rw [← Algebra.smul_def]
    exact N.smul_mem c hx
  | add b c _ _ ib ic =>
    intro x hx
    rw [add_mul]
    exact N.add_mem (ib x hx) (ic x hx)
  | mul b c _ _ ib ic =>
    intro x hx
    rw [mul_assoc]
    exact ib _ (ic x hx)

include ne in
theorem ratio_generators (i : ι) (M : Submodule k K) (s : Finset K) (z : K)
    (span : ∀ x, x ∈ M ↔ ∃ y ∈ Submodule.span
      (Algebra.adjoin k (Set.range (fun j => u j / u i))) (s : Set K), y * z = x) :
    Operators.generated ((ratios u k ne).chart i) M := by
  refine ⟨s.image (· * z),?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact (span _).mpr ⟨y,Submodule.subset_span hy,rfl⟩
  · intro N stable sub x hx
    obtain ⟨y,hy,rfl⟩ := (span _).mp hx
    clear hx
    induction hy using Submodule.span_induction with
    | mem w hw => exact sub _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)
    | zero => rw [zero_mul]; exact N.zero_mem
    | add a b _ _ h g => rw [add_mul]; exact N.add_mem h g
    | smul b a _ h =>
      change b.val * a * z ∈ N
      rw [mul_assoc]
      exact ratio_algebra u ne i N stable _ b.property _ h

end
end ACSP.Polarization.Finiteness.Diagram

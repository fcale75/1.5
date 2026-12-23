import ACSP.ValuationIntegrality

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

theorem finite_span {K : Type} [Field K] [Algebra k K] (A B : Subalgebra k K)
    (fg : B.FG) (sub : A ≤ B) (integral : ∀ x ∈ B, IsIntegral A x) :
    ∃ s : Finset K, ∀ x : K, x ∈ B ↔ x ∈ Submodule.span A (s : Set K) := by
  obtain ⟨t,ht⟩ := fg
  have tsub : (t : Set K) ⊆ B := ht ▸ Algebra.subset_adjoin (R := k) (s := (t : Set K))
  obtain ⟨s,hs⟩ := fg_adjoin_of_finite t.finite_toSet (fun x hx => integral x (tsub hx))
  refine ⟨s,fun x => ?_⟩
  rw [hs,Subalgebra.mem_toSubmodule]
  constructor
  · have h : B ≤ (Algebra.adjoin A (t : Set K)).restrictScalars k := by
      rw [← ht]
      exact Algebra.adjoin_le (fun _ h => Algebra.subset_adjoin h)
    exact fun m => h m
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem y hy => exact tsub hy
    | algebraMap a => exact sub a.property
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy

end
end ACSP.Polarization.Finiteness

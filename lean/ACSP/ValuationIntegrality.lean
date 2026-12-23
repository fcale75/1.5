import ACSP.ValuationChart

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

theorem valuation_test {K : Type} [Field K] [Algebra k K] (A : Subalgebra k K)
    (s : K) (h : ∀ V : ValuationSubring K, (A : Set K) ⊆ V → s ∈ V) :
    IsIntegral A s := by
  change s ∈ (integralClosure A.toSubring K).toSubring
  have e := iInf_valuationSubring_superset (s := (A.toSubring : Set K))
  rw [Subring.closure_eq] at e
  rw [← e,Subring.mem_iInf]
  exact fun V => h V.val V.property

theorem chart_integral [IsProper p] [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)
    (U : X.Opens) [Nonempty U]
    (A : Subalgebra k X.functionField)
    (recip : ∀ x : X, ∃ (W : X.Opens) (_ : Nonempty W) (_ : x ∈ W) (f : Γ(X,W)),
      (x ∈ X.basicOpen f → x ∈ U) ∧
      ∃ b ∈ A, X.germToFunctionField W f * b = 1)
    (s : Γ(X,U)) : IsIntegral A (X.germToFunctionField U s) := by
  apply valuation_test
  intro V h
  exact chart_mem (p := p) U A recip V (fun c => h (hk c ▸ A.algebraMap_mem c)) h s

end
end ACSP.Polarization.Finiteness

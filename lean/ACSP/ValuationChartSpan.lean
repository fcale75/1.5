import ACSP.ValuationSpan
import ACSP.ValuationChartAlgebra

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1400000
variable {k : Type} [Field k] {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {p : X ⟶ Spec (CommRingCat.of k)}

variable [Algebra k X.functionField]
    (hk : ∀ c : k, algebraMap k X.functionField c = (fieldMap p) c)

include hk in
/-- The image in the function field of the ring of regular functions
on a chart is finite over the algebra of its projective coordinates. -/
theorem chart_span [IsProper p] {U : X.Opens} [Nonempty U] (aff : IsAffineOpen U)
    (T : Set X.functionField)
    (reg : ∀ b ∈ T, ∃ a : Γ(X,U), X.germToFunctionField U a = b)
    (recip : ∀ x : X, ∃ (W : X.Opens) (_ : Nonempty W) (_ : x ∈ W) (f : Γ(X,W)),
      (x ∈ X.basicOpen f → x ∈ U) ∧
      ∃ b ∈ T, X.germToFunctionField W f * b = 1) :
    ∃ s : Finset X.functionField, ∀ x : X.functionField,
      (∃ a : Γ(X,U), X.germToFunctionField U a = x) ↔
      x ∈ Submodule.span (Algebra.adjoin k T) (s : Set X.functionField) := by
  obtain ⟨B,fg,mem⟩ := chart_fg hk aff
  have sub : Algebra.adjoin k T ≤ B :=
    Algebra.adjoin_le fun b h => (mem b).mpr (reg b h)
  have int : ∀ x ∈ B, IsIntegral (Algebra.adjoin k T) x := by
    intro x h
    obtain ⟨a,rfl⟩ := (mem x).mp h
    refine chart_integral hk U _ ?_ a
    intro y
    obtain ⟨W,ne,hy,f,m,b,hb,e⟩ := recip y
    exact ⟨W,ne,hy,f,m,b,Algebra.subset_adjoin hb,e⟩
  obtain ⟨s,hs⟩ := finite_span _ _ fg sub int
  exact ⟨s,fun x => (mem x).symm.trans (hs x)⟩

end
end ACSP.Polarization.Finiteness

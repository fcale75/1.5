import ACSP.DihedralStableColumns
import Mathlib.LinearAlgebra.Trace

/-! # Changing the split basis preserves the adjugate involution -/
namespace ACSP.Hermitian.Orders
open Module Submodule Matrix
open scoped Matrix
noncomputable section
variable {K : Type} [Field K]
    (c : Basis (Fin 2) K (Fin 2 → K))
local notation "M" => Matrix (Fin 2) (Fin 2) K

def inBasis : M ≃ₐ[K] M :=
  Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv c)

theorem inBasis_apply (X : M) (i j : Fin 2) :
    inBasis c X i j = c.repr (X *ᵥ c j) i :=
  LinearMap.toMatrix_apply c c (Matrix.toLin' X) i j

theorem inBasis_trace (X : M) :
    (inBasis c X).trace = X.trace :=
  (LinearMap.trace_eq_matrix_trace K c (Matrix.toLin' X)).symm.trans X.trace_toLin'_eq

theorem inBasis_adj (X : M) :
    inBasis c X.adjugate = (inBasis c X).adjugate := by
  have adj (Y : M) : Y.adjugate = Y.trace • (1 : M) - Y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjugate_fin_two,Matrix.trace,Fin.sum_univ_two]
  rw [adj,adj,map_sub,map_smul,map_one,inBasis_trace]

variable {p : ℕ} [Fact p.Prime] {L : Submodule ℤ_[p] (Fin 2 → ℚ_[p])}
    [Submodule.IsLattice ℚ_[p] L] (b : Basis (Fin 2) ℤ_[p] L)

theorem basis_lattice :
    Submodule.span ℤ_[p] (Set.range (b.extendOfIsLattice ℚ_[p])) = L := by
  have eq : ⇑(b.extendOfIsLattice ℚ_[p]) = L.subtype ∘ b :=
    funext (Basis.extendOfIsLattice_apply ℚ_[p] b)
  rw [eq,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]

theorem integral_in_basis (X : Matrix (Fin 2) (Fin 2) ℚ_[p])
    (stable : ∀ v ∈ L, X *ᵥ v ∈ L) :
    ∃ Y, scalarMatrix p Y = inBasis (b.extendOfIsLattice ℚ_[p]) X := by
  have int (i j : Fin 2) :
      ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = inBasis (b.extendOfIsLattice ℚ_[p]) X i j := by
    rw [inBasis_apply]
    apply (Basis.mem_span_iff_repr_mem ℤ_[p] _ _).mp _ i
    rw [basis_lattice,Basis.extendOfIsLattice_apply]
    exact stable _ (b j).property
  choose Y e using int
  exact ⟨Matrix.of Y, Matrix.ext e⟩

end
end ACSP.Hermitian.Orders

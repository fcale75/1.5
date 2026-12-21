import ACSP.CharacterProjector

/-! # A trace test for a sum of distinct characters -/
namespace ACSP.Wild.Average
open Matrix
open scoped Matrix
noncomputable section
variable {N k J : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [Field k] [Fintype J] [DecidableEq J] (A : Average N k)
    (ρ : N →* GL J k) (χ : J → N →* kˣ)

include A in
theorem character_vector (sm : IsLocallyConstant ρ) (lc : ∀ i, IsLocallyConstant (χ i))
    (tr : ∀ g, (ρ g).val.trace = ∑ i, (χ i g).val)
    (a : N) (sep : Function.Injective (fun i => χ i a)) (i : J) :
    ∃ v : J → k, v ≠ 0 ∧ ∀ x, (ρ x).val *ᵥ v = (χ i x).val • v := by
  have nz : ∃ j, A.integral (fun g => (χ i g).val * (ρ g⁻¹).val j j) ≠ 0 := by
    by_contra! h
    have e := A.projector_trace ρ χ lc tr a sep i
    simp only [h,Finset.sum_const_zero,zero_ne_one] at e
  obtain ⟨j,hj⟩ := nz
  exact ⟨_,fun e => hj (congrFun e j),A.projector_column ρ χ sm lc i j⟩

include A in
theorem diagonalize_trace (sm : IsLocallyConstant ρ) (lc : ∀ i, IsLocallyConstant (χ i))
    (tr : ∀ g, (ρ g).val.trace = ∑ i, (χ i g).val)
    (a : N) (sep : Function.Injective (fun i => χ i a)) :
    ∃ B : GL J k, ∀ x, (ρ x).val * B.val = B.val * diagonal (fun i => (χ i x).val) := by
  choose v nz ev using A.character_vector ρ χ sm lc tr a sep
  have ind := Module.End.eigenvectors_linearIndependent' (toLin' (ρ a).val)
    (fun i => (χ i a).val) (fun _ _ e => sep (Units.ext e)) v
    (fun i => ⟨Module.End.mem_eigenspace_iff.mpr (ev i a),nz i⟩)
  let B : Matrix J J k := Matrix.of (fun i j => v j i)
  have unit : IsUnit B := Matrix.linearIndependent_cols_iff_isUnit.mp ind
  refine ⟨unit.unit,fun x => ?_⟩
  rw [IsUnit.unit_spec]
  ext i j
  rw [mul_diagonal,mul_comm (B i j)]
  exact congrFun (ev j x) i

end
end ACSP.Wild.Average

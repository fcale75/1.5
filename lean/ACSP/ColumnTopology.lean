import ACSP.ForceDivision

/-! # The matrix topology and the action of the local plane -/
namespace ACSP.Cayley.Double
open Matrix Hermitian Topology Filter
open scoped Matrix
noncomputable section
variable {K D : Type} [Field K] [Ring D] [StarRing D] [Algebra K D] (d : Kˣ)
local notation "H" => gram (D := D) (d : K)

omit [StarRing D] in
theorem gram_inverse : gram (D := D) (d : K)⁻¹ * H = 1 := by
  rw [gram,gram,diagonal_mul_diagonal,← diagonal_one]
  apply congrArg diagonal
  funext i
  fin_cases i <;> simp [← map_mul]

theorem inverse_formula (g : isometries H) :
    gram (D := D) (d : K)⁻¹ * g.val.valᴴ * H = g.val.inv := by
  have h : g.val.valᴴ * H * g.val.val = H := g.property
  rw [Matrix.mul_assoc,← Matrix.mul_one (g.val.valᴴ * H),← g.val.val_inv,
    ← Matrix.mul_assoc _ g.val.val g.val.inv,
    h,← Matrix.mul_assoc,gram_inverse,Matrix.one_mul]

variable [TopologicalSpace D] [IsTopologicalRing D] [ContinuousStar D]

theorem column_topology : IsInducing (fun g : isometries H => g.val.val) := by
  let f := fun m : Mat D =>
    (m,MulOpposite.op (gram (D := D) (d : K)⁻¹ * mᴴ * H))
  have cf : Continuous f := continuous_id.prodMk (MulOpposite.continuous_op.comp
    ((continuous_const.mul continuous_id.matrix_conjTranspose).mul continuous_const))
  refine IsInducing.of_comp (Units.continuous_val.comp continuous_subtype_val) cf ?_
  have e : f ∘ (fun g : isometries H => g.val.val) =
      (Units.embedProduct (Mat D)) ∘ (Subtype.val : isometries H → _) := by
    funext g
    unfold f
    simp only [Function.comp_apply,inverse_formula]
    rfl
  rw [e]
  exact Units.isEmbedding_embedProduct.isInducing.comp IsInducing.subtypeVal

theorem column_small {A : Type} [One A] [TopologicalSpace A] {η : isometries H → A}
    (ct : Continuous η) (one : η 1 = 1) :
    ∀ W ∈ 𝓝 (1 : A), ∃ V ∈ 𝓝 (1 : Mat D), ∀ g : isometries H, g.val.val ∈ V → η g ∈ W := by
  intro W hw
  have n : η ⁻¹' W ∈ 𝓝 1 := ct.continuousAt.preimage_mem_nhds (one.symm ▸ hw)
  rw [(column_topology d).nhds_eq_comap,mem_comap] at n
  obtain ⟨V,hV,h⟩ := n
  exact ⟨V,hV,fun _ hg => h hg⟩

end
end ACSP.Cayley.Double

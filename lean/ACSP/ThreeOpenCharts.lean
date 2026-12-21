import ACSP.TwoCharts

/-! # Three open charts with a common point -/
namespace ACSP.TwoCharts
open Set Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {U V W : Set X}

theorem simply_union (u : IsOpen U) (v : IsOpen V)
    (a : IsSimplyConnected U) (b : IsSimplyConnected V) (meet : IsPathConnected (U ∩ V)) :
    IsSimplyConnected (U ∪ V) := by
  let f := (Subtype.val : (U ∪ V : Set X) → X)
  have eq (A : Set X) (h : A ⊆ U ∪ V) : f '' (f ⁻¹' A) = A := by
    exact Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x,h hx⟩,rfl⟩)
  have sa : IsSimplyConnected (f ⁻¹' U) := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,eq U subset_union_left]
    exact a
  have sb : IsSimplyConnected (f ⁻¹' V) := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,eq V subset_union_right]
    exact b
  have both : IsPathConnected ((f ⁻¹' U) ∩ (f ⁻¹' V)) := by
    rw [← preimage_inter,IsInducing.subtypeVal.isPathConnected_iff,eq _ (inter_subset_left.trans subset_union_left)]
    exact meet
  exact simply_connected (u.preimage continuous_subtype_val) (v.preimage continuous_subtype_val)
    (fun x => x.property) sa sb both

theorem three_charts (u : IsOpen U) (v : IsOpen V) (w : IsOpen W)
    (cover : ∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ W)
    (a : IsSimplyConnected U) (b : IsSimplyConnected V) (c : IsSimplyConnected W)
    (uv : IsPathConnected (U ∩ V)) (uw : IsPathConnected (U ∩ W))
    (vw : IsPathConnected (V ∩ W)) (o : X) (ou : o ∈ U) (ov : o ∈ V) (ow : o ∈ W) :
    SimplyConnectedSpace X := by
  apply simply_connected u (v.union w) cover a (simply_union v w b c vw)
  rw [inter_union_distrib_left]
  exact uv.union uw ⟨o,⟨ou,ov⟩,ou,ow⟩

end
end ACSP.TwoCharts

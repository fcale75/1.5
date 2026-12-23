import ACSP.WhittakerDepth
import Mathlib.Analysis.Normed.Ring.Units

/-! # Small compact open congruence subgroups -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}

open scoped Matrix.Norms.Elementwise
attribute [local instance] matrixUltra

theorem depth_open (small : ‖r.val‖ < 1) : IsOpen (depth r small : Set (G)) := by
  have h := (isOpen_closedBall (1 : M) (norm_pos_iff.mpr r.ne_zero).ne').preimage
    (show Continuous (Units.val : (G) → M) from Units.continuous_val)
  convert! h using 1
  ext g
  exact (congrArg (· ≤ ‖r.val‖) (dist_eq_norm g.val 1).symm).to_iff

theorem depth_small [LocallyCompactSpace (GL (Fin 2) P)]
    {W : Set (G)} (near : W ∈ 𝓝 (1 : G)) :
    ∃ (r : Pˣ) (small : ‖r.val‖ < 1), IsCompact (depth r small : Set (G)) ∧
      (depth r small : Set (G)) ⊆ W := by
  obtain ⟨C,cp,mem⟩ := exists_compact_mem_nhds (1 : G)
  have h := inter_mem near mem
  rw [Units.isClosedEmbedding_embedProduct.isEmbedding.isInducing.nhds_eq_comap,mem_comap] at h
  obtain ⟨B,hB,sub⟩ := h
  obtain ⟨A,ha,D,hd,inc⟩ := mem_prod_iff.mp (show B ∈ 𝓝 (1 : M) ×ˢ 𝓝 (MulOpposite.op (1 : M))
    from by rw [← nhds_prod_eq]; exact hB)
  have hd' : MulOpposite.op ⁻¹' D ∈ 𝓝 (1 : M) :=
    MulOpposite.opHomeomorph.continuous.continuousAt hd
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem ha hd')
  obtain ⟨z,hz,lt⟩ := NormedField.exists_norm_lt P (lt_min pos zero_lt_one)
  let r := Units.mk0 z (norm_pos_iff.mp hz)
  have small : ‖r.val‖ < 1 := (lt_min_iff.mp lt).2
  have inc : (depth r small : Set (G)) ⊆ W ∩ C := by
    intro g hg
    apply sub
    apply inc
    have b (x : G) (hx : x ∈ depth r small) : x.val ∈ A ∩ MulOpposite.op ⁻¹' D := by
      apply ball
      rw [Metric.mem_ball,dist_eq_norm]
      exact lt_of_le_of_lt hx (lt_min_iff.mp lt).1
    exact ⟨(b g hg).1,(b g⁻¹ ((depth r small).inv_mem hg)).2⟩
  exact ⟨r,small,cp.of_isClosed_subset (⟨depth r small,depth_open small⟩ :
    OpenSubgroup (G)).isClosed (fun _ m => (inc m).2),fun _ m => (inc m).1⟩

end
end ACSP.ClassSet.Kirillov

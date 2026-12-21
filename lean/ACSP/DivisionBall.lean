import ACSP.DivisionLevel
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Lemmas

/-! # Small levels at the ramified place

Cut down an arbitrary compact open subgroup by bounding the distance
to one in the division factor. If the bound is sufficiently small,
the resulting subgroup contains the whole ball in that factor.
-/
namespace ACSP.ClassSet
open Detection Topology
noncomputable section

variable {D A : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem small_unit {x : D} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  rw [sub_eq_add_neg] at h
  have e : ‖(-1:D)‖ = 1 := by rw [norm_neg,norm_one]
  exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := x) (y := -1)
    (h.trans_le (e ▸ le_max_right ‖x‖ ‖(-1:D)‖))).trans e

def unitBall (D : Type) [NormedDivisionRing D] [IsUltrametricDist D]
    (b : ℝ) (pos : 0 < b) (lt : b < 1) : OpenSubgroup Dˣ where
  carrier := {x | ‖x.val - 1‖ ≤ b}
  one_mem' := by simpa using pos.le
  mul_mem' := by
    intro x y hx hy
    change ‖x.val * y.val - 1‖ ≤ b
    rw [show x.val * y.val - 1 = (x.val - 1) * y.val + (y.val - 1) by
      rw [sub_mul,one_mul,sub_add_sub_cancel]]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le _ hy
    rw [norm_mul,small_unit (x := y.val) (lt_of_le_of_lt hy lt),mul_one]
    exact hx
  inv_mem' := by
    intro x hx
    change ‖(x⁻¹).val - 1‖ ≤ b
    rw [show (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) by
      rw [mul_sub,mul_one,Units.inv_mul,neg_sub],norm_neg,norm_mul,
      Units.val_inv_eq_inv_val,norm_inv,small_unit (x := x.val) (lt_of_le_of_lt hx lt),
      inv_one,one_mul]
    exact hx
  isOpen' := by
    have eq : {x : Dˣ | ‖x.val - 1‖ ≤ b} = Units.val ⁻¹' Metric.closedBall (1:D) b := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_preimage,Metric.mem_closedBall,dist_eq_norm]
    rw [eq]
    exact (IsUltrametricDist.isOpen_closedBall _ pos.ne').preimage Units.continuous_val

theorem DivisionLevel.refine (w : Factor Dˣ A) (inc : Continuous w.incl)
    (pr : Continuous w.proj) (E : OpenSubgroup A) (cp : IsCompact (E : Set A)) :
    ∃ V : OpenSubgroup A, V ≤ E ∧ IsCompact (V : Set A) ∧ DivisionLevel w V.toSubgroup := by
  have near : w.incl ⁻¹' (E : Set A) ∈ 𝓝 (1:Dˣ) :=
    (E.isOpen.preimage inc).mem_nhds (show w.incl 1 ∈ E by rw [map_one]; exact E.one_mem)
  rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap, Filter.mem_comap] at near
  obtain ⟨W,nW,sub⟩ := near
  obtain ⟨a,ha,sm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp nW
  obtain ⟨b,pos,le⟩ := exists_between (lt_min ha zero_lt_one)
  obtain ⟨ba,lt⟩ := lt_min_iff.mp le
  let M := unitBall D b pos lt
  have incl (x : Dˣ) (hx : x ∈ M) : w.incl x ∈ E := by
    apply sub
    apply sm
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact le_trans hx ba.le
  let V := E ⊓ OpenSubgroup.comap w.proj pr M
  have fact (x : Dˣ) : w.incl x ∈ V ↔ x ∈ M := by
    unfold V
    rw [OpenSubgroup.mem_inf,OpenSubgroup.mem_comap,w.left]
    exact ⟨And.right,fun h => ⟨incl x h,h⟩⟩
  have ve : V ≤ E := inf_le_left
  exact ⟨V,ve,cp.of_isClosed_subset V.isClosed ve,
    fun u hu => (fact _).mpr (OpenSubgroup.mem_inf.mp (show u ∈ V from hu)).2,⟨b,fact⟩⟩

end
end ACSP.ClassSet

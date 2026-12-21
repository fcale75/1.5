import ACSP.Transgression
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # A small open subgroup on which the character vanishes -/
namespace ACSP.Kernel
open Topology
noncomputable section

theorem double_norm {z : Circle} (h : ‖z‖ < 1/4) : ‖z+z‖ = 2 * ‖z‖ := by
  obtain ⟨x⟩ := z
  let a := x - round x • (1:ℝ)
  have e : (a : Circle) = (x : Circle) := by
    unfold a
    rw [AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]
  have val : ‖(x : Circle)‖ = |a| := by
    unfold a
    rw [AddCircle.norm_eq,inv_one,one_mul,zsmul_eq_mul]
  change ‖(x : Circle)‖ < 1/4 at h
  change ‖(x : Circle)+(x : Circle)‖ = 2 * ‖(x : Circle)‖
  rw [val,← e,← AddCircle.coe_add,← two_mul]
  rw [val] at h
  have b : |2*a| ≤ |(1:ℝ)|/2 := by rw [abs_mul,abs_two,abs_one]; linarith
  rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr b,abs_mul,abs_two]

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem small_circle {C : Type} [Group C] [TopologicalSpace C] [CompactSpace C]
    [IsTopologicalGroup C] (f : C → Circle) (ct : Continuous f)
    (add : ∀ x y, f (x*y) = f x + f y) (V : Subgroup C) (op : IsOpen (V : Set C))
    (small : ∀ x ∈ V, ‖f x‖ < 1/4) : ∀ x ∈ V, f x = 0 := by
  obtain ⟨a,ha,max⟩ := (V.isClosed_of_isOpen op).isCompact.exists_isMaxOn
    ⟨1,V.one_mem⟩ ct.norm.continuousOn
  have m : ‖f (a*a)‖ ≤ ‖f a‖ := max (V.mul_mem ha ha)
  rw [add,double_norm (small a ha)] at m
  intro x hx
  exact norm_le_zero_iff.mp (le_trans (show ‖f x‖ ≤ ‖f a‖ from max hx) (by linarith))

theorem open_inside [TotallyDisconnectedSpace E] (L : Subgroup E) (op : IsOpen (L : Set E))
    (cp : IsCompact (L : Set E)) {W : Set E} (o : IsOpen W) (h : 1 ∈ W) :
    ∃ V : Subgroup E, IsOpen (V : Set E) ∧ (V : Set E) ⊆ W := by
  have := isCompact_iff_compactSpace.mp cp
  obtain ⟨N,H⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.preimage (continuous_subtype_val (p := fun x => x ∈ L))) (show (1 : L).val ∈ W from h)
  refine ⟨N.toSubgroup.map L.subtype,op.isOpenMap_subtype_val _ N.toOpenSubgroup.isOpen,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact H hx

theorem zero_on_intersection [TotallyDisconnectedSpace E] (L : Subgroup E)
    (op : IsOpen (L : Set E)) (cp : IsCompact (L : Set E))
    {N : Subgroup E} [CompactSpace N] (f : N → Circle) (ct : Continuous f)
    (add : ∀ x y, f (x*y) = f x + f y) :
    ∃ V : Subgroup E, IsOpen (V : Set E) ∧ ∀ x : N, x.val ∈ V → f x = 0 := by
  have o : IsOpen {x : N | ‖f x‖ < 1/4} := isOpen_lt ct.norm continuous_const
  obtain ⟨W,ow,e⟩ := isOpen_induced_iff.mp o
  have one : f 1 = 0 := add_left_cancel (a := f 1) (by rw [← add,mul_one,add_zero])
  have h : (1:N) ∈ Subtype.val ⁻¹' W := by
    rw [e]
    change ‖f 1‖ < 1/4
    rw [one,norm_zero]
    norm_num
  obtain ⟨V,ov,sub⟩ := open_inside L op cp ow h
  refine ⟨V,ov,small_circle f ct add (V.comap N.subtype)
    (ov.preimage continuous_subtype_val) (fun x hx => ?_)⟩
  exact (show x ∈ {x : N | ‖f x‖ < 1/4} by rw [← e]; exact sub hx)

end
end ACSP.Kernel

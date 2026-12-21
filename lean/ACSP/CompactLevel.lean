import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Separation.Profinite

/-! # A compact open subgroup inside a prescribed neighborhood

Take a compact open neighborhood W of one and its stabilizer under
left translation. Compactness supplies a neighborhood preserving W.
-/
namespace ACSP.ClassSet
open Topology
open scoped Pointwise

theorem compact_level {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [LocallyCompactSpace A] [T2Space A] [TotallyDisconnectedSpace A]
    {B : Set A} (near : B ∈ 𝓝 (1:A)) :
    ∃ E : OpenSubgroup A, IsCompact (E : Set A) ∧ (E : Set A) ⊆ B := by
  obtain ⟨C,⟨nC,cp⟩,sub⟩ := (compact_basis_nhds (1:A)).mem_iff.mp near
  obtain ⟨W,(cl : IsClopen W),one,small⟩ :=
    loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp nC
  have cw := cp.of_isClosed_subset cl.isClosed small
  have hit : ({1} : Set A) ×ˢ W ⊆ (fun p : A × A => p.1 * p.2) ⁻¹' W := by
    rintro ⟨x,y⟩ ⟨(rfl : x = 1),hy⟩
    exact show 1 * y ∈ W by rwa [one_mul]
  obtain ⟨U,_,op,_,oU,big,prod⟩ := generalized_tube_lemma isCompact_singleton cw
    (cl.isOpen.preimage continuous_mul) hit
  have trans (x : A) (hx : x ∈ U) : x • W ⊆ W :=
    Set.smul_set_subset_iff.mpr fun {y} hy => prod (show (x,y) ∈ _ from ⟨hx,big hy⟩)
  let S := MulAction.stabilizer A W
  have opS : IsOpen (S : Set A) := by
    apply S.isOpen_of_mem_nhds (g := 1)
    have o : (1:A) ∈ U := oU rfl
    refine Filter.mem_of_superset ((op.inter op.inv).mem_nhds ⟨o,show (1:A)⁻¹ ∈ U by rwa [inv_one]⟩) ?_
    rintro x ⟨hx,hix⟩
    apply MulAction.mem_stabilizer_iff.mpr
    refine Set.Subset.antisymm (trans x hx) ?_
    simpa only [inv_inv] using Set.smul_set_subset_iff_subset_inv_smul_set.mp (trans x⁻¹ hix)
  let E : OpenSubgroup A := ⟨S,opS⟩
  have inc : (E : Set A) ⊆ W := by
    intro x hx
    have h : x • W = W := MulAction.mem_stabilizer_iff.mp (show x ∈ S from hx)
    have mem : x • (1:A) ∈ x • W := Set.smul_mem_smul_set one
    rwa [h,smul_eq_mul,mul_one] at mem
  exact ⟨E,cw.of_isClosed_subset E.isClosed inc,inc.trans (small.trans sub)⟩

end ACSP.ClassSet

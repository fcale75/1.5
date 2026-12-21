import Mathlib.Topology.Baire.LocallyCompactRegular
import ACSP.KrasnerEntries

/-! # A compact group representation over an algebraic closure has finite coefficients

Krasner gives a countable cover of the image by matrices over finite
extensions. Baire gives an open piece over one such field. Finitely many
translates then cover the group. -/
namespace ACSP.Hecke
open Filter Topology IntermediateField Matrix
open scoped Classical
noncomputable section
variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] {L : Type} [NormedField L] [NormedAlgebra K L] [IsAlgClosure K L]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {n : Type} [Fintype n] [DecidableEq n]

variable [T2Space G]

omit [DecidableEq n] in
theorem field_on_open (f : G → Matrix n n L) (ct : Continuous f) :
    ∃ M : Matrix n n L, ∃ U : Set G, IsOpen U ∧ U.Nonempty ∧
      ∀ g ∈ U, ∀ i j, f g i j ∈ entryField K M := by
  let _ : TopologicalSpace.PseudoMetrizableSpace (Matrix n n L) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (n → n → L))
  obtain ⟨C,count,dense⟩ := (isCompact_range ct).isSeparable
  have : Countable C := count.to_subtype
  let A (N : C) := {g : G | ∀ i j, f g i j ∈ entryField K N.val}
  have closed (N : C) : IsClosed (A N) := by
    have fin := entry_finite K N.val
    have cls : IsClosed (entryField K N.val : Set L) :=
      (entryField K N.val).toSubalgebra.toSubmodule.closed_of_finiteDimensional
    simp only [A,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => cls.preimage (ct.matrix_elem i j)
  have cover : ⋃ N, A N = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    have h := dense (Set.mem_range_self (f := f) g)
    obtain ⟨N,hn,hc⟩ := (mem_closure_iff_nhds.mp h) _ (nearby_matrix K (f g))
    exact Set.mem_iUnion.mpr ⟨⟨N,hc⟩,hn⟩
  obtain ⟨N,h⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  exact ⟨N.val,_,isOpen_interior,h,fun _ hg => interior_subset hg⟩

variable [IsTopologicalGroup G]

theorem finite_coefficients (ρ : G →* GL n L)
    (ct : ∀ i j, Continuous fun g => (ρ g).val i j) :
    ∃ E : IntermediateField K L, FiniteDimensional K E ∧ ∀ g i j, (ρ g).val i j ∈ E := by
  obtain ⟨M,U,op,⟨u,hu⟩,mem⟩ := field_on_open K (fun g => (ρ g).val) (continuous_matrix ct)
  let V (g : G) := {x | g⁻¹ * x ∈ U}
  have cover : Set.univ ⊆ ⋃ g, V g := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x*u⁻¹,?_⟩
    change (x*u⁻¹)⁻¹*x ∈ U
    simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] using hu
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun g => op.preimage (continuous_const.mul continuous_id)) cover
  let m : Option s → Matrix n n L := fun i => i.elim M (fun g => (ρ g.val).val)
  let E := IntermediateField.adjoin K
    (Set.range fun p : Option s × n × n => m p.1 p.2.1 p.2.2)
  have allmem (r : Option s) (i j : n) : m r i j ∈ E :=
    IntermediateField.subset_adjoin K _ ⟨(r,i,j),rfl⟩
  have le : entryField K M ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact allmem none i j
  refine ⟨E,IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _),?_⟩
  intro x i j
  obtain ⟨g,hg,h⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  have e : ρ x = ρ g * ρ (g⁻¹*x) := by rw [← map_mul,mul_inv_cancel_left]
  rw [e,Units.val_mul,Matrix.mul_apply]
  exact sum_mem fun l _ => E.mul_mem (allmem (some ⟨g,hg⟩) i l) (le (mem _ h l j))

end
end ACSP.Hecke

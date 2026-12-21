import ACSP.StableLattice
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Topology.Baire.Lemmas

/-! # Controlling fields of matrix entries by approximation -/
namespace ACSP.Hecke
open Filter Topology IntermediateField Matrix
open scoped Classical
noncomputable section
variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] {L : Type} [NormedField L] [NormedAlgebra K L] [IsAlgClosure K L]
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {n : Type} [Fintype n] [DecidableEq n]

theorem nearby_field (x : L) : ∀ᶠ y in 𝓝 x, x ∈ K⟮y⟯ := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  have sep := Algebra.IsSeparable.isSeparable K x
  have near : ∀ᶠ y in 𝓝 x, ∀ z ∈ (minpoly K x).rootSet L, x ≠ z →
      ‖x - y‖ < ‖x - z‖ := by
    apply ((minpoly K x).rootSet_finite L).eventually_all.mpr
    intro z _
    by_cases h : x = z
    · exact Eventually.of_forall fun _ ne => False.elim (ne h)
    have pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have ct : Continuous (fun y : L => ‖x - y‖) := by fun_prop
    have lt : ‖x - x‖ < ‖x - z‖ := by simpa only [sub_self,norm_zero] using pos
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds lt)] with y hy
    exact fun _ => hy
  filter_upwards [near] with y hy
  exact IsKrasner.krasner sep (IsAlgClosed.splits _) (Algebra.IsIntegral.isIntegral y)
    (fun z hz => hy z ((isConjRoot_iff_mem_minpoly_rootSet sep.isIntegral).mp hz))

def entryField (M : Matrix n n L) : IntermediateField K L :=
  IntermediateField.adjoin K (Set.range fun p : n × n => M p.1 p.2)

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [DecidableEq n] in
theorem entry_finite (M : Matrix n n L) : FiniteDimensional K (entryField K M) := by
  unfold entryField
  exact IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [IsAlgClosure K L] [Fintype n] [DecidableEq n] in
theorem entry_mem (M : Matrix n n L) (i j : n) : M i j ∈ entryField K M :=
  IntermediateField.subset_adjoin K _ ⟨(i,j),rfl⟩

omit [DecidableEq n] in
theorem nearby_matrix (M : Matrix n n L) :
    ∀ᶠ N in 𝓝 M, ∀ i j, M i j ∈ entryField K N := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ct : Continuous (fun N : Matrix n n L => N i j) := continuous_id.matrix_elem i j
  filter_upwards [ct.continuousAt.eventually (nearby_field K (M i j))] with N h
  exact (adjoin_simple_le_iff.mpr (entry_mem K N i j)) h

end
end ACSP.Hecke

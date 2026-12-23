import ACSP.DihedralMatrixLevel

/-! # Compact open subgroups for a closed matrix representation -/
namespace ACSP.Hermitian.Orders.MatrixLevel
open Matrix
noncomputable section
variable {X I : Type} [Ring X] [DecidableEq I] (R : Subring X) (a : X)
    (ha : a + a = 1)

open Arithmetic Topology
variable [Fintype I] {G : Type} [Group G] (π : G →* Matrix I I X)
    [TopologicalSpace X] [IsTopologicalRing X] [TopologicalSpace G] [IsTopologicalGroup G]

def level (ha : a + a = 1) (op : IsOpen (R : Set X)) (ct : Continuous π) :
    OpenSubgroup G := by
  refine ⟨subgroup R a π ha,?_⟩
  have h : IsOpen {g : G | congruent R a (π g)} := by
    simp only [congruent,Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      op.preimage (continuous_const.mul ((ct.sub continuous_const).matrix_elem i j))
  exact h.inter (h.preimage continuous_inv)

theorem compact (op : IsOpen (R : Set X)) (cp : IsCompact (R : Set X))
    (emb : IsClosedEmbedding π) (ha : a + a = 1) :
    CompactSpace (level R a π ha op emb.continuous) := by
  apply isCompact_iff_compactSpace.mp
  have c : IsCompact {M : Matrix I I X | ∀ i j, M i j ∈ R} :=
    LocalIsometry.vectors_compact (I := I) _
      (LocalIsometry.vectors_compact (I := I) _ cp)
  apply (emb.isCompact_preimage c).of_isClosed_subset (level R a π ha op emb.continuous).isClosed
  intro g hg
  exact integral R a ha hg.1

end
end ACSP.Hermitian.Orders.MatrixLevel

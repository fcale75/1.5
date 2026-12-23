import ACSP.ReflectionTrace

/-! Choose a clopen set meeting each pair of opposite points on a
given compact support exactly once. -/
namespace ACSP.Weil
variable {X : Type} [TopologicalSpace X] [AddCommGroup X] [ContinuousNeg X]

theorem clopen_pairs {K : Set X} (compact : IsCompact K)
    (sep : ∀ x ∈ K, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ -x ∉ U) :
    ∃ S : Set X, IsClopen S ∧ (∀ x ∈ S, -x ∉ S) ∧ ∀ x ∈ K, x ∈ S ∨ -x ∈ S := by
  classical
  choose U c mem neg using (fun x : K => sep x x.property)
  let V (i : K) := U i \ (Neg.neg ⁻¹' U i)
  have cl (i : K) : IsClopen (V i) := (c i).diff ((c i).preimage continuous_neg)
  have dis (i : K) (x : X) (hx : x ∈ V i) : -x ∉ V i := fun h => hx.2 h.1
  have cover : K ⊆ ⋃ i, V i := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x,hx⟩,mem _,neg _⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover V (fun i => (cl i).isOpen) cover
  suffices ∀ t : Finset K, ∃ S : Set X, IsClopen S ∧ (∀ x ∈ S, -x ∉ S) ∧
      ∀ i ∈ t, ∀ x ∈ V i, x ∈ S ∨ -x ∈ S by
    obtain ⟨S,hS,d,e⟩ := this s
    refine ⟨S,hS,d,fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨h,m⟩ := Set.mem_iUnion.mp hi
    exact e i h x m
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨∅,isClopen_empty,by simp,by simp⟩
  | @insert i t _ ih =>
    obtain ⟨S,hS,d,e⟩ := ih
    let T := V i \ (Neg.neg ⁻¹' S)
    refine ⟨S ∪ T,hS.union ((cl i).diff (hS.preimage continuous_neg)),?_,?_⟩
    · intro x hx hn
      rcases hx with h|h <;> rcases hn with j|j
      · exact d x h j
      · exact j.2 (show - -x ∈ S by simpa using h)
      · exact h.2 j
      · exact dis i x h.1 j.1
    intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl|hj
    · by_cases a : -x ∈ S
      · exact Or.inr (Or.inl a)
      exact Or.inl (Or.inr ⟨hx,a⟩)
    exact (e j hj x hx).imp Or.inl Or.inl

end ACSP.Weil

import Mathlib.Topology.Connected.LocallyConnected

/-! # Removing disjoint open horoballs

The only geometry needed here is a connected subset of the complement
containing the boundary of each deleted open set. Local connectedness
makes the argument work without any local finiteness hypothesis.
-/
namespace ACSP.Arithmetic.Horoball
open Set Topology
variable {X ι : Type} [TopologicalSpace X] (U W : ι → Set X)
  (op : ∀ i, IsOpen (U i)) (bd : ∀ i, frontier (U i) ⊆ W i)

def outside (U : ι → Set X) : Set X := {x | ∀ i, x ∉ U i}

def enlarge (A : Set X) : Set X :=
  {x | (x ∈ outside U ∧ x ∈ A) ∨ ∃ i, x ∈ U i ∧ (W i ∩ A).Nonempty}

include op bd in
theorem cross {S : Set X} (h : IsPreconnected S) {x y : X} (a : x ∈ S) (b : y ∈ S)
    (i : ι) (p : x ∉ U i) (q : y ∈ U i) : (W i ∩ S).Nonempty := by
  by_contra ne
  apply p
  refine h.subset_of_closure_inter_subset (op i) ⟨y,b,q⟩ ?_ a
  rintro z ⟨hz,hS⟩
  by_contra nz
  exact ne ⟨z,bd i (by rw [(op i).frontier_eq]; exact ⟨hz,nz⟩),hS⟩

variable [LocallyConnectedSpace X]

include op bd in
theorem enlarge_open {A : Set X} (h : IsOpen A) : IsOpen (enlarge U W A) := by
  rw [isOpen_iff_mem_nhds]
  rintro x (⟨p,a⟩ | ⟨i,hi,w⟩)
  · obtain ⟨S,sub,os,hx,c⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      inferInstance x _ (h.mem_nhds a)
    refine Filter.mem_of_superset (os.mem_nhds hx) ?_
    intro y hy
    by_cases t : y ∈ outside U
    · exact Or.inl ⟨t,sub hy⟩
    change ¬ ∀ i, y ∉ U i at t
    push Not at t
    obtain ⟨i,hi⟩ := t
    obtain ⟨z,hz,b⟩ := cross U W op bd c.2 hx hy i (p i) hi
    exact Or.inr ⟨i,hi,z,hz,sub b⟩
  exact Filter.mem_of_superset ((op i).mem_nhds hi) fun _ hy => Or.inr ⟨i,hy,w⟩

variable [PreconnectedSpace X]

include op bd in
theorem connected (apart : ∀ i j, (U i ∩ U j).Nonempty → i = j)
    (out : ∀ i, W i ⊆ outside U) (conn : ∀ i, IsPreconnected (W i))
    (base : (outside U).Nonempty) : IsConnected (outside U) := by
  refine ⟨base,?_⟩
  rintro A B a b cover ⟨x,hx,ax⟩ ⟨y,hy,by'⟩
  have full : univ ⊆ enlarge U W A ∪ enlarge U W B := by
    intro z _
    by_cases h : z ∈ outside U
    · exact (cover h).imp (fun u => Or.inl ⟨h,u⟩) (fun u => Or.inl ⟨h,u⟩)
    change ¬ ∀ i, z ∉ U i at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨w,hw,_⟩ := cross U W op bd isPreconnected_univ (mem_univ x) (mem_univ z) i (hx i) hi
    exact (cover (out i hw)).imp (fun u => Or.inr ⟨i,hi,w,hw,u⟩) (fun u => Or.inr ⟨i,hi,w,hw,u⟩)
  obtain ⟨z,_,p,q⟩ := isPreconnected_univ _ _ (enlarge_open U W op bd a)
    (enlarge_open U W op bd b) full ⟨x,mem_univ _,Or.inl ⟨hx,ax⟩⟩ ⟨y,mem_univ _,Or.inl ⟨hy,by'⟩⟩
  rcases p with ⟨h,u⟩|⟨i,hi,u⟩ <;> rcases q with ⟨k,v⟩|⟨j,hj,v⟩
  · exact ⟨z,h,u,v⟩
  · exact (h j hj).elim
  · exact (k i hi).elim
  have e := apart i j ⟨z,hi,hj⟩
  subst j
  obtain ⟨w,hw,r⟩ := conn i A B a b ((out i).trans cover) u v
  exact ⟨w,out i hw,r⟩

end ACSP.Arithmetic.Horoball

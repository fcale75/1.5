import ACSP.SpSimple
import ACSP.ShearFixed
import ACSP.OddMatrixLevel

/-!
# Normal generation in a dense subgroup

Let j have dense image in a local symplectic group. A normal subgroup
containing the inverse image of a neighbourhood of one is everything.
Its image has normal closure in the topological sense, and a nonzero
lower shear near one cannot be central.
-/
namespace ACSP.Theta
open Sp Matrix Filter Topology
attribute [local instance] Arithmetic.OddProduct.symplectic_topology
variable {D H : Type} [Group D] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {j : D →* H} {K : Set H} {N : Subgroup D} [nN : N.Normal]

theorem normal_of_dense (dense : DenseRange j) :
    (N.map j).topologicalClosure.Normal := by
  let C := (N.map j).topologicalClosure
  have closed := (N.map j).isClosed_topologicalClosure
  constructor
  intro x hx g
  refine dense.induction_on (p := fun g => g * x * g⁻¹ ∈ C) g
    (closed.preimage (show Continuous fun g : H => g * x * g⁻¹ by fun_prop)) ?_
  intro d
  have sub : (N.map j : Set H) ⊆ {y | j d * y * (j d)⁻¹ ∈ C} := by
    rintro _ ⟨n,hn,rfl⟩
    apply subset_closure (s := (N.map j : Set H))
    exact ⟨_,nN.conj_mem _ hn d,by rw [map_mul,map_mul,map_inv]⟩
  exact closure_minimal sub (closed.preimage
    (show Continuous fun y : H => j d * y * (j d)⁻¹ by fun_prop)) hx

omit nN in
theorem contained (dense : DenseRange j) (op : IsOpen K)
    (incl : ∀ d, j d ∈ K → d ∈ N) : K ⊆ ((N.map j).topologicalClosure : Set H) := by
  intro x hx
  apply mem_closure_iff.mpr
  intro V hV v
  obtain ⟨d,hd,hd'⟩ := dense.exists_mem_open (hV.inter op) ⟨x,v,hx⟩
  exact ⟨j d,hd,_,incl d hd',rfl⟩

omit nN in
theorem full (op : IsOpen K) (one : 1 ∈ K) (incl : ∀ d, j d ∈ K → d ∈ N)
    (top : (N.map j).topologicalClosure = ⊤) : N = ⊤ := by
  apply top_unique
  intro d _
  have m : j d ∈ (N.map j).topologicalClosure := by rw [top]; trivial
  let V := (fun x : H => x⁻¹ * j d) ⁻¹' K
  have o : IsOpen V := op.preimage (continuous_inv.mul continuous_const)
  obtain ⟨_,h,n,hn,rfl⟩ := mem_closure_iff.mp m V o (by simpa [V] using one)
  have a : n⁻¹*d ∈ N := incl _ (by rw [map_mul,map_inv]; exact h)
  simpa only [mul_inv_cancel_left] using N.mul_mem hn a

variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]

theorem noncentral (i : I) {t : P} (nt : t ≠ 0) :
    bottomScalar I t ∉ Subgroup.center (GroupSp I P) := by
  intro c
  have eq := Subgroup.mem_center_iff.mp c (upper 1 isSymm_one)
  have e : fromBlocks 1 1 0 1 * fromBlocks 1 0 (t • (1 : Matrix I I P)) 1 =
      fromBlocks 1 0 (t • (1 : Matrix I I P)) 1 * fromBlocks 1 1 0 1 :=
    congrArg Subtype.val eq
  rw [fromBlocks_multiply,fromBlocks_multiply] at e
  have z := congrArg (fun A : Matrix (I ⊕ I) (I ⊕ I) P => A (.inl i) (.inl i)) e
  simp at z
  exact nt z

theorem dense_symplectic [CharZero P] (i : I) {j : D →* GroupSp I P}
    (dense : DenseRange j) {K : Set (GroupSp I P)} (op : IsOpen K)
    (one : 1 ∈ K) (incl : ∀ d, j d ∈ K → d ∈ N) : N = ⊤ := by
  have := normal_of_dense (N := N) dense
  apply full op one incl
  rcases normal_subgroup (N.map j).topologicalClosure with c|e
  · have zero : bottomScalar I (0 : P) = 1 := by
      apply Subtype.ext
      change fromBlocks 1 0 ((0:P) • (1 : Matrix I I P)) 1 = 1
      rw [zero_smul,fromBlocks_one]
    have nb : ∀ᶠ t in 𝓝[≠] (0 : P), bottomScalar I t ∈ K :=
      ((op.preimage continuous_lower).eventually_mem
        (show bottomScalar I 0 ∈ K by rw [zero]; exact one)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,nt⟩ := (nb.and self_mem_nhdsWithin).exists
    exact (noncentral i nt (c (contained dense op incl ht))).elim
  exact e

end ACSP.Theta

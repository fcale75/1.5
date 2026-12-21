import ACSP.RationalTopology

/-!
# Nondiscreteness at a finite set of places

Each completed algebra contains a copy of its local ground field.
A nonzero sequence tending to zero in the product and density of
the rational points give small nonzero rational quaternions.
-/
namespace ACSP.Hermitian
open Filter Topology

variable {I : Type*} [Nonempty I] {A : I → Type*} [∀ i, NormedRing (A i)]
    [∀ i, Nontrivial (A i)] {D : Type*} [DivisionRing D] [TopologicalSpace D]
    {f : D →+* ∀ i, A i} (P : I → Type*) [∀ i, NontriviallyNormedField (P i)]
    [∀ i, NormedAlgebra (P i) (A i)]

include P in
theorem topology_nondiscrete (h : IsInducing f) (dense : DenseRange f) :
    NeBot (𝓝[≠] (0:D)) := by
  choose x pos small using fun i => NormedField.exists_norm_lt_one (P i)
  let y (n : ℕ) (i : I) := algebraMap (P i) (A i) ((x i)^n)
  have lim : Tendsto y atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have c := (continuous_algebraMap (P i) (A i)).tendsto 0
    rw [map_zero] at c
    exact c.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (small i))
  have nz (n : ℕ) : y n ≠ 0 := by
    intro e
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (map_ne_zero (algebraMap (P i) (A i))).mpr
      (pow_ne_zero n (norm_pos_iff.mp (pos i))) (congrFun e i)
  constructor
  intro bot
  have a : (∅ : Set D) ∈ 𝓝[≠] (0:D) := by rw [bot]; simp
  obtain ⟨U,hU,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp a
  rw [h.nhds_eq_comap,map_zero,mem_comap] at hU
  obtain ⟨V,hV,inc⟩ := hU
  obtain ⟨n,hn⟩ := (lim.eventually (interior_mem_nhds.mpr hV)).exists
  obtain ⟨z,mem,ne⟩ := dense.exists_mem_open
    (isOpen_interior.inter (isOpen_compl_singleton (x := 0))) ⟨y n,hn,nz n⟩
  have hz : z ≠ 0 := by
    intro e
    exact ne (show f z = 0 by rw [e,map_zero])
  exact sub (a := z) ⟨inc (show f z ∈ V from interior_subset mem),hz⟩

end ACSP.Hermitian

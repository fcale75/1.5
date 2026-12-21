import ACSP.PairScale

/-! # The open local condition on the two entries of a point -/
namespace ACSP.Cayley.Composition
open Filter Topology
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NonAssocRing O] [Module K O] [StarRing O] [TopologicalSpace O]
    [IsTopologicalAddGroup O] [ContinuousSMul K O] (C : Composition K O)
    (cr : Continuous C.re) (cn : Continuous C.norm)

include cr cn in
theorem open_division : IsOpen {p : O × O | C.division p.1 p.2} := by
  have cp : Continuous C.pure := continuous_id.sub (cr.smul continuous_const)
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x,y⟩ ⟨hx,hy,div⟩
  have u := cp.comp (continuous_fst (Y := O))
  have v := cp.comp (continuous_snd (X := O))
  have a := cn.comp u
  have b := cn.comp v
  have e := cn.comp (u.add v)
  have co : ContinuousAt (fun p : O × O => C.coefficient p.1 p.2) (x,y) :=
    ((a.add b).sub e).continuousAt.div (continuous_const.mul a).continuousAt
      (mul_ne_zero two_ne_zero hx)
  have s : ContinuousAt (fun p : O × O => C.second p.1 p.2) (x,y) :=
    v.continuousAt.add (co.smul u.continuousAt)
  have t : ContinuousAt (fun p : O × O => (-C.norm (C.pure p.1), -C.norm (C.second p.1 p.2)))
      (x,y) := a.continuousAt.neg.prodMk_nhds (cn.continuousAt.comp s).neg
  filter_upwards [t.tendsto.eventually (division_near (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy) div)] with p h
  exact ⟨neg_ne_zero.mp h.1,neg_ne_zero.mp h.2.1,h.2.2⟩

variable [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]

omit [CompleteSpace K] [IsTopologicalAddGroup O] in
theorem accumulates {x y : O} (h : C.division x y) :
    ((0,0) : O × O) ∈ closure {p : O × O | C.division p.1 p.2} := by
  have f : Continuous (fun a : K => (a • x,a • y)) :=
    (continuous_id.smul continuous_const).prodMk (continuous_id.smul continuous_const)
  have t : Tendsto (fun a : K => (a • x,a • y)) (𝓝[≠] (0:K)) (𝓝 (0,0)) := by
    simpa only [zero_smul] using (f.tendsto (0 : K)).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto t
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact C.division_smul ha ha h

include cr cn in
theorem open_conditions {A : Type} [TopologicalSpace A] [One A]
    {f : A → O × O} (ct : Continuous f) (openAt : 𝓝 ((0,0) : O × O) ≤ map f (𝓝 1))
    {d : A → K} (cd : Continuous d) (nd : d 1 ≠ 0) {x y : O} (h : C.division x y) :
    ∃ Z : Set A, IsOpen Z ∧ (1 : A) ∈ closure Z ∧
      ∀ a ∈ Z, d a ≠ 0 ∧ C.division (f a).1 (f a).2 := by
  let U := {a : A | d a ≠ 0}
  have ou : IsOpen U := isOpen_ne_fun cd continuous_const
  let V := {p : O × O | C.division p.1 p.2}
  refine ⟨U ∩ f ⁻¹' V,ou.inter ((C.open_division cr cn).preimage ct),?_,fun _ ha => ha⟩
  rw [mem_closure_iff_nhds]
  intro W hW
  have n : f '' (W ∩ U) ∈ 𝓝 ((0,0) : O × O) :=
    openAt (image_mem_map (inter_mem hW (ou.mem_nhds nd)))
  obtain ⟨_,⟨a,⟨aw,au⟩,rfl⟩,av⟩ := mem_closure_iff_nhds.mp (C.accumulates h) _ n
  exact ⟨a,aw,au,av⟩

end
end ACSP.Cayley.Composition

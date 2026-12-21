import ACSP.CocompactConjugation

/-!
# A noncompact kernel forces a whole simple factor

Suppose Γ projects injectively and densely to L. For a closed subgroup
H containing Γ, local constancy of the projection on H would make its
kernel compact. Indeed, only finitely many elements of Γ can occur in
a fixed compact set of representatives times the kernel.
-/
namespace ACSP.Detection.Factor
open Topology Filter Subgroup ClassSet
noncomputable section
variable {A L : Type} [Group A] [Group L] [TopologicalSpace A] [TopologicalSpace L]
    [IsTopologicalGroup A] [IsTopologicalGroup L] {H : Subgroup A}
    (v : Factor L A) (inc : Continuous v.incl) (pr : Continuous v.proj)

omit [TopologicalSpace L] in
theorem bounded_kernel {Γ : Subgroup A} (cl : IsClosed (H : Set A))
    (sub : Γ ≤ H) (cc : CompactClasses Γ) (inj : Function.Injective (v.proj.comp Γ.subtype))
    (small : ∀ᶠ h : A in 𝓝 1, h ∈ H → v.proj h = 1) :
    ∃ D : Set A, IsCompact D ∧ ∀ h ∈ H, v.proj h = 1 → h ∈ D := by
  obtain ⟨C,cp,cover⟩ := cc
  let K := C ∩ (H : Set A)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (cp.inter_right cl)
  let f : K → L := fun k => (v.proj k.val)⁻¹
  have lc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ct : Continuous (fun y : K => y.val * x.val⁻¹) :=
      continuous_subtype_val.mul continuous_const
    have near : Tendsto (fun y : K => y.val * x.val⁻¹) (𝓝 x) (𝓝 1) := by
      simpa using ct.tendsto x
    filter_upwards [near.eventually small] with y hy
    have eq := hy (H.mul_mem y.property.2 (H.inv_mem x.property.2))
    rwa [map_mul,map_inv,mul_inv_eq_one,← inv_inj] at eq
  let S := (v.proj.comp Γ.subtype) ⁻¹' Set.range f
  have fin : S.Finite := lc.range_finite.preimage inj.injOn
  refine ⟨_,(fin.image Γ.subtype).isCompact.mul cp,?_⟩
  intro x hx h
  obtain ⟨g,hg,k,hk,rfl⟩ := cover x
  have kh : k ∈ H := by simpa using H.mul_mem (H.inv_mem (sub hg)) hx
  have gs : (⟨g,hg⟩ : Γ) ∈ S := by
    refine ⟨⟨k,hk,kh⟩,?_⟩
    change (v.proj k)⁻¹ = v.proj g
    rw [map_mul] at h
    exact (eq_inv_of_mul_eq_one_left h).symm
  exact ⟨g,⟨⟨g,hg⟩,gs,rfl⟩,k,hk,rfl⟩

omit [IsTopologicalGroup A] in
include inc in
theorem normal_of_dense (cl : IsClosed (H : Set A))
    (dense : DenseRange (v.proj.comp H.subtype)) : (H.comap v.incl).Normal := by
  constructor
  intro x hx y
  refine dense.induction_on (p := fun y => y * x * y⁻¹ ∈ H.comap v.incl) y
    (cl.preimage (inc.comp ((continuous_id.mul continuous_const).mul continuous_inv))) ?_
  intro h
  change v.incl (v.proj h.val * x * (v.proj h.val)⁻¹) ∈ H
  rw [← v.conjugate_incl]
  exact H.mul_mem (H.mul_mem h.property hx) (H.inv_mem h.property)

include inc pr in
theorem full_of_unbounded [T1Space L] [Finite (center L)]
    {Γ : Subgroup A} (cl : IsClosed (H : Set A)) (sub : Γ ≤ H) (cc : CompactClasses Γ)
    (inj : Function.Injective (v.proj.comp Γ.subtype)) (dense : DenseRange (v.proj.comp Γ.subtype))
    (unbounded : ∀ D : Set A, IsCompact D → ∃ h ∈ H, v.proj h = 1 ∧ h ∉ D)
    (normal : CentralOrFull L)
    (V : OpenSubgroup L) (cp : IsCompact (V : Set L)) (proper : V.toSubgroup ≠ ⊤)
    (S : Set L) (cs : IsCompact S) (gen : Subgroup.closure S = ⊤) :
    ∀ x, v.incl x ∈ H := by
  have dh : DenseRange (v.proj.comp H.subtype) :=
    dense.mono (by rintro _ ⟨g,rfl⟩; exact ⟨⟨g,sub g.property⟩,rfl⟩)
  rcases normal _ (v.normal_of_dense inc cl dh) with central|full
  · have core : V.toSubgroup.normalCore ≤ center L := by
      rcases normal _ V.toSubgroup.normalCore_normal with h|h
      · exact h
      exact (proper (top_unique (h ▸ V.toSubgroup.normalCore_le))).elim
    have cc' : CompactClasses H := by
      obtain ⟨C,c,cover⟩ := cc
      refine ⟨C,c,fun x => ?_⟩
      obtain ⟨g,hg,k,hk,e⟩ := cover x
      exact ⟨g,sub hg,k,hk,e⟩
    have b := v.bounded_conjugates inc pr cl cc' central V cp S cs gen
    have z : ((center L : Set L) \ {1}).Finite := (Set.toFinite _).sdiff
    have near : ((center L : Set L) \ {1})ᶜ ∈ 𝓝 (v.proj 1) :=
      z.isClosed.isOpen_compl.mem_nhds (by simp)
    have small : ∀ᶠ h : A in 𝓝 1, h ∈ H → v.proj h = 1 := by
      filter_upwards [b,pr.continuousAt near] with h hc nz
      intro hh
      exact by_contra fun ne => nz ⟨core (hc hh),ne⟩
    obtain ⟨D,cpD,bound⟩ := v.bounded_kernel cl sub cc inj small
    obtain ⟨x,hx,e,out⟩ := unbounded D cpD
    exact (out (bound x hx e)).elim
  intro x
  exact show x ∈ H.comap v.incl by rw [full]; trivial

end
end ACSP.Detection.Factor

import ACSP.Levels

/-!
# Realizing a character at one open level

Let H be a subgroup of a compact open subgroup B. Every locally
constant additive character of H extends to an open subgroup between
H and B. In the unitary application H is the inverse image of the
specified level at t, with trivial factors at all other places.
-/
namespace ACSP.Levels
open Kernel Topology

variable {E k : Type*} [Group E] [Field k] [TopologicalSpace E]
    [IsTopologicalGroup E] [TotallyDisconnectedSpace E] {H : Subgroup E}

theorem extend_compact_level (B : OpenSubgroup E) (cp : IsCompact (B : Set E))
    (le : H ≤ B.toSubgroup) (f : V H k) :
    ∃ (U : OpenSubgroup E) (h : H ≤ U.toSubgroup), U ≤ B ∧
      ∃ F : V U.toSubgroup k, restrict h F = f := by
  have : CompactSpace B.toSubgroup := isCompact_iff_compactSpace.mp cp
  obtain ⟨S,op,eq⟩ := isOpen_induced_iff.mp (f.property.2.isOpen_fiber 0)
  have one : 1 ∈ S := by
    change (1 : H) ∈ Subtype.val ⁻¹' S
    rw [eq]
    exact at_one f
  have o : IsOpen (B.toSubgroup.subtype ⁻¹' S) := op.preimage continuous_subtype_val
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  let M := N.toOpenSubgroup.toSubgroup
  have : M.Normal := N.isNormal'
  have : DiscreteTopology (B.toSubgroup ⧸ M) := QuotientGroup.discreteTopology N.toOpenSubgroup.isOpen
  let π := QuotientGroup.mk' M
  let a := π.comp (Subgroup.inclusion le)
  have ker : a.rangeRestrict.ker ≤ (asHom f).ker := by
    intro x hx
    have e : π (Subgroup.inclusion le x) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hx)
    have mem : x ∈ Subtype.val ⁻¹' S := sub ((QuotientGroup.eq_one_iff _).mp e)
    rw [eq] at mem
    exact MonoidHom.mem_ker.mpr (congrArg Multiplicative.ofAdd (show f.val x = 0 from mem))
  let b := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨asHom f,ker⟩
  have e (x : H) : b (a.rangeRestrict x) = asHom f x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨_,ker⟩ _
  let R := a.range.comap π
  have isOpen : IsOpen (R : Set B.toSubgroup) :=
    (isOpen_discrete (a.range : Set (B.toSubgroup ⧸ M))).preimage
      (show Continuous π from QuotientGroup.continuous_mk)
  let U : OpenSubgroup E :=
    ⟨R.map B.toSubgroup.subtype,B.isOpen.isOpenMap_subtype_val _ isOpen⟩
  have h : H ≤ U.toSubgroup :=
    fun x hx => ⟨Subgroup.inclusion le ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩,rfl⟩
  have ub : U.toSubgroup ≤ B.toSubgroup := Subgroup.map_subtype_le R
  have mem (x : U.toSubgroup) : π (Subgroup.inclusion ub x) ∈ a.range := by
    obtain ⟨y,hy,ey⟩ := x.property
    have same : Subgroup.inclusion ub x = y := Subtype.ext ey.symm
    rw [same]
    exact hy
  let j := (π.comp (Subgroup.inclusion ub)).codRestrict a.range mem
  have c : Continuous j := (QuotientGroup.continuous_mk.comp
    (show Continuous (Subgroup.inclusion ub) from continuous_subtype_val.subtype_mk _)).subtype_mk _
  let F : V U.toSubgroup k := ⟨fun x => (b (j x)).toAdd,fun x y => by
    simp only [map_mul,toAdd_mul],
    (IsLocallyConstant.of_discrete (fun z => (b z).toAdd)).comp_continuous c⟩
  exact ⟨U,h,ub,F,Subtype.ext (funext fun x => congrArg Multiplicative.toAdd (e x))⟩

end ACSP.Levels

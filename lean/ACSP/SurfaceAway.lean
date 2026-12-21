import ACSP.OpenComponent

/-!
# Shrinking the level away from the split prime

Fix one compact open level U. The homomorphism β records the components
away from t. Every open subgroup containing its kernel contains the
inverse image of a sufficiently small open normal subgroup. Indeed the
image of the compact complement is closed and misses the identity.
-/
namespace ACSP.Levels
open Topology
noncomputable section

variable {A B : Type} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
    {U : OpenSubgroup A} {β : U.toSubgroup →* B} (ct : Continuous β)

def cut (ct : Continuous β) (N : OpenNormalSubgroup B) : OpenSubgroup A where
  toSubgroup := (N.toOpenSubgroup.toSubgroup.comap β).map U.toSubgroup.subtype
  isOpen' := U.isOpen.isOpenMap_subtype_val _ (N.toOpenSubgroup.isOpen.preimage ct)

theorem cut_iff (N : OpenNormalSubgroup B) (x : A) :
    x ∈ cut ct N ↔ ∃ h : x ∈ U, β ⟨x,h⟩ ∈ N := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  rintro ⟨h,hx⟩
  exact ⟨⟨_,h⟩,hx,rfl⟩

variable [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    [T2Space B] (cp : IsCompact (U : Set A))

omit [TotallyDisconnectedSpace B] [CompactSpace B] [T2Space B] in
include cp in
theorem cut_compact (N : OpenNormalSubgroup B) : IsCompact (cut ct N : Set A) := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  exact ((N.toOpenSubgroup.isClosed.preimage ct).isCompact).image continuous_subtype_val

include cp in
theorem cut_inside (V : OpenSubgroup A) (le : β.ker.map U.toSubgroup.subtype ≤ V.toSubgroup) :
    ∃ N : OpenNormalSubgroup B, cut ct N ≤ V := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.mp cp
  let D := (U.toSubgroup.subtype ⁻¹' (V : Set A))ᶜ
  have closed : IsClosed (β '' D) :=
    (((V.isOpen.preimage continuous_subtype_val).isClosed_compl.isCompact).image ct).isClosed
  have one : (1:B) ∈ (β '' D)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact hx (le (show x.val ∈ β.ker.map U.toSubgroup.subtype from
      ⟨x,MonoidHom.mem_ker.mpr e,rfl⟩))
  obtain ⟨N,sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    closed.isOpen_compl one
  refine ⟨N,?_⟩
  intro x hx
  obtain ⟨h,m⟩ := (cut_iff ct N x).mp hx
  by_contra bad
  exact sub m ⟨⟨x,h⟩,bad,rfl⟩

def awayLevels {R : Subgroup A} (eq : β.ker.map U.toSubgroup.subtype = R) :
    ComponentLevels R where
  good := Set.range (cut ct)
  contains := by
    rintro _ ⟨N,rfl⟩
    rw [← eq]
    rintro _ ⟨x,hx,rfl⟩
    exact (cut_iff ct N _).mpr ⟨x.property,by
      change β x ∈ N
      rw [MonoidHom.mem_ker.mp hx]
      exact N.toOpenSubgroup.one_mem⟩
  base := by
    let N : OpenNormalSubgroup B := ⟨⊤,Subgroup.normal_top⟩
    exact ⟨cut ct N,⟨N,rfl⟩,cut_compact ct cp N⟩
  refine V h := by
    obtain ⟨N,le⟩ := cut_inside ct cp V (eq.symm ▸ h)
    exact ⟨_,⟨N,rfl⟩,le⟩

variable {R M : Type} [Group R] [Group M] {L : Subgroup M} (β₀ : L →* B)
    (N : OpenNormalSubgroup B)

def cutGroup : Subgroup M :=
  (N.toOpenSubgroup.toSubgroup.comap β₀).map L.subtype

omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] in
theorem cutGroup_le : cutGroup β₀ N ≤ L := Subgroup.map_subtype_le _

omit [TotallyDisconnectedSpace B] [T2Space B] in
theorem cutGroup_fg [Group.FG L] : Group.FG (cutGroup β₀ N) := by
  let P := N.toOpenSubgroup.toSubgroup
  have : Finite (B ⧸ P) := P.quotient_finite_of_isOpen N.toOpenSubgroup.isOpen
  have : P.FiniteIndex := P.finiteIndex_of_finite_quotient
  let X := P.comap β₀
  let f := (L.subtype.comp X.subtype).codRestrict (cutGroup β₀ N)
    (fun x => ⟨x.val,x.property,rfl⟩)
  have sur : Function.Surjective f := by
    rintro ⟨_,y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  exact Group.fg_of_surjective sur

omit [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B] [T2Space B] in
theorem cut_level {f : R →* M} {d : R →* A}
    (base : ∀ y, f y ∈ L ↔ d y ∈ U)
    (compat : ∀ y (h : f y ∈ L), β₀ ⟨_,h⟩ = β ⟨_,(base y).mp h⟩)
    (y : R) : f y ∈ cutGroup β₀ N ↔ d y ∈ cut ct N := by
  rw [cut_iff]
  constructor
  · rintro ⟨x,hx,e⟩
    have h : f y ∈ L := e ▸ x.property
    have eq : x = ⟨f y,h⟩ := Subtype.ext e
    refine ⟨(base y).mp h,?_⟩
    rw [← compat y h,← eq]
    exact hx
  rintro ⟨h,m⟩
  have hy := (base y).mpr h
  exact ⟨⟨_,hy⟩,(show β₀ ⟨_,hy⟩ ∈ N by rw [compat]; exact m),rfl⟩

end
end ACSP.Levels

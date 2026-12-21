import ACSP.SimilitudeCosets

/-!
# Finite generation at a single level suffices

Inside a fixed group of rational points, two compact open levels
have commensurable inverse images. Schreier gives finite generation
of the intersection. Adjoining coset representatives then gives
generators for the other level.
-/
namespace ACSP.Picard.Sim.Cosets
open Subgroup
noncomputable section
variable {B R G : Type} [Group B] [Group R] [Group G]

theorem fg_overgroup (H : Subgroup B) [FiniteIndex H] [Group.FG H] : Group.FG B := by
  obtain ⟨S,hS,fin⟩ := (Subgroup.fg_iff H).mp ((Group.fg_iff_subgroup_fg _).mp inferInstance)
  choose s hs using QuotientGroup.mk_surjective (s := H)
  apply Group.fg_iff.mpr
  refine ⟨S ∪ Set.range s,top_unique ?_,fin.union (Set.finite_range _)⟩
  intro b _
  let a := s (QuotientGroup.mk b)
  have h : a⁻¹ * b ∈ H := QuotientGroup.eq.mp (hs _)
  have ha : a ∈ Subgroup.closure (S ∪ Set.range s) :=
    Subgroup.subset_closure (Or.inr ⟨_,rfl⟩)
  have le : H ≤ Subgroup.closure (S ∪ Set.range s) :=
    hS.ge.trans (Subgroup.closure_mono Set.subset_union_left)
  simpa using (Subgroup.closure (S ∪ Set.range s)).mul_mem ha (le h)

theorem fg_interchange (H J : Subgroup B) [Group.FG H]
    (hj : IsFiniteRelIndex J H) (hh : IsFiniteRelIndex H J) : Group.FG J := by
  let e : J.subgroupOf H ≃* H.subgroupOf J := {
    toFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    invFun := fun x => ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  have := isFiniteRelIndex_iff_finiteIndex.mp hj
  have := isFiniteRelIndex_iff_finiteIndex.mp hh
  have : Group.FG (H.subgroupOf J) :=
    Group.fg_of_surjective (f := e.toMonoidHom) e.surjective
  exact fg_overgroup (H.subgroupOf J)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem inverse_index (J : Subgroup B) (r : B →* G) (H W : Subgroup G)
    (op : IsOpen (W : Set G)) (cp : IsCompact (H : Set G)) :
    IsFiniteRelIndex (J ⊓ W.comap r) (J ⊓ H.comap r) := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp cp
  have : (W.subgroupOf H).FiniteIndex :=
    finiteIndex_iff_finite_quotient.mpr (Subgroup.quotient_finite_of_isOpen _
      (op.preimage continuous_subtype_val))
  let J₀ := J ⊓ H.comap r
  let a := (r.comp J₀.subtype).codRestrict H (fun x => x.property.2)
  have e : (J ⊓ W.comap r).subgroupOf J₀ = (W.subgroupOf H).comap a := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨x.property.1,h⟩⟩
  rw [isFiniteRelIndex_iff_finiteIndex,e]
  infer_instance

variable {T I : Type} [Group T] {t : ℕ} [Fact t.Prime] {Γ : Subgroup B}
    (δ : Γ →* T) (r : B →* GroupAt ℚ_[t] I) (K : Subgroup T)

theorem lattice_eq (q : ℕ) :
    lattice δ r K q = (K.comap δ).map Γ.subtype ⊓ (fullLevel t I q).comap r := by
  ext x
  rw [mem]
  constructor
  · rintro ⟨h,hK,hx⟩
    exact ⟨⟨⟨_,h⟩,hK,rfl⟩,hx⟩
  rintro ⟨⟨a,ha,rfl⟩,hx⟩
  exact ⟨a.property,ha,hx⟩

theorem conjugate_fg [Finite I] [Group.FG (lattice δ r K 0)] (a : GroupAt ℚ_[t] I) (q : ℕ) :
    Group.FG (lattice δ ((MulAut.conj a).toMonoidHom.comp r) K q) := by
  apply fg_interchange (lattice δ r K 0)
  · rw [lattice_eq,lattice_eq,← Subgroup.comap_comap]
    exact inverse_index _ _ _ _ ((full_open q).preimage
      (show Continuous (MulAut.conj a).toMonoidHom from
        (continuous_const.mul continuous_id).mul continuous_const))
      (isCompact_iff_compactSpace.mpr (full_compact 0))
  rw [lattice_eq,lattice_eq,← Subgroup.comap_comap]
  have cp : IsCompact ((fullLevel t I q).comap (MulAut.conj a).toMonoidHom :
      Set (GroupAt ℚ_[t] I)) := by
    have e : ((fullLevel t I q).comap (MulAut.conj a).toMonoidHom :
        Set (GroupAt ℚ_[t] I)) = MulAut.conj a⁻¹ '' (fullLevel t I q : Set _) := by
      ext x
      change MulAut.conj a x ∈ fullLevel t I q ↔ _
      rw [map_inv]
      constructor
      · intro h
        exact ⟨_,h,(MulAut.conj a).symm_apply_apply x⟩
      rintro ⟨y,hy,rfl⟩
      exact ((MulAut.conj a).apply_symm_apply y).symm ▸ hy
    rw [e]
    exact (isCompact_iff_compactSpace.mpr (full_compact q)).image
      ((continuous_const.mul continuous_id).mul continuous_const)
  exact inverse_index _ _ _ _ (full_open 0) cp

end
end ACSP.Picard.Sim.Cosets


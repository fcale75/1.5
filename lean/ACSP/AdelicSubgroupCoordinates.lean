import ACSP.CentralChange
import ACSP.ProductInclusion
import ACSP.AdelicBox

/-! # The adelic closure of a subgroup given by local closed embeddings -/
namespace ACSP.Arithmetic
open Topology Filter
noncomputable section
variable {ι R T : Type} [Group R] [Group T] {M N : LocalGroups ι}
    {ρ : R →* N.H} {S : Subgroup R} {δ : T →* M.H}
    (i : LocalGroups.Inclusion M N) (α : T ≃* S)
    (square : ∀ x, ρ (α x).val = i.hom (δ x)) (dense : DenseRange δ)

include square dense in
theorem subgroup_coordinates :
    ∃ e : M.H ≃ₜ* adelic ρ S, ∀ g, (e g).val = i.hom g := by
  let U : N.Box := ⟨N.K,fun v => isCompact_iff_compactSpace.mpr (N.compact v),
    Eventually.of_forall (fun _ => rfl)⟩
  have : LocallyCompactSpace N.H :=
    U.level_compact.locallyCompactSpace_of_mem_nhds_of_group (U.level.isOpen.mem_nhds U.level.one_mem)
  have proper : IsProperMap i.hom :=
    isProperMap_iff_isCompact_preimage.mpr ⟨i.continuous,fun _ h => i.compact _ h⟩
  have closed : IsClosedEmbedding i.hom :=
    .of_continuous_injective_isClosedMap i.continuous i.injective proper.isClosedMap
  have mem (g : M.H) : i.hom g ∈ adelic ρ S := by
    refine dense.induction_on g ((Subgroup.isClosed_topologicalClosure _).preimage i.continuous) ?_
    exact fun t => (S.map ρ).le_topologicalClosure ⟨_,(α t).property,square t⟩
  let f := i.hom.codRestrict (adelic ρ S) mem
  have emb : IsEmbedding f := closed.isEmbedding.codRestrict _ mem
  have onto : Function.Surjective f := by
    intro y
    have inc : S.map ρ ≤ i.hom.range := by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨t,ht⟩ := α.surjective ⟨x,hx⟩
      exact ⟨δ t,by rw [← square,ht]⟩
    obtain ⟨g,h⟩ := Subgroup.topologicalClosure_minimal _ inc closed.isClosed_range y.property
    exact ⟨g,Subtype.ext h⟩
  let e := emb.toHomeomorphOfSurjective onto
  exact ⟨{ e with map_mul' := map_mul f },fun _ => rfl⟩

theorem inclusion_supported (v : ι) (g : M.H) :
    g ∈ (M.factor v).incl.range ↔ i.hom g ∈ (N.factor v).incl.range := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(i.single v x).symm⟩
  rintro ⟨y,h⟩
  have eq : y = i.b v ((M.factor v).proj g) := by
    rw [← (N.factor v).left y,h]
    rfl
  exact ⟨(M.factor v).proj g,i.injective (by rw [i.single,← eq,h])⟩

include square dense in
theorem central_subgroup_coordinates (v : ι) (h : CentralAway δ v) :
    CentralInSubgroup ρ S v := by
  obtain ⟨e,he⟩ := subgroup_coordinates i α square dense
  have := (N.factor v).normal.comap (adelic ρ S).subtype
  refine CentralModulo.transport (H := (M.factor v).incl.range)
    (factor_closed _ (M.inclusion v) (M.projection v))
    ((factor_closed _ (N.inclusion v) (N.projection v)).preimage continuous_subtype_val)
    α e (fun x => Subtype.ext ((square x).trans (he _).symm)) ?_ ⟨(M.factor v).normal,h⟩
  intro g
  change _ ↔ (e g).val ∈ (N.factor v).incl.range
  rw [he]
  exact inclusion_supported i v g

end
end ACSP.Arithmetic

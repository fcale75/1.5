import ACSP.CyclicFirstInequality

/-! # The cyclic extension over the quadratic field of the two lines -/
namespace ACSP.TwoLines.Quadratic
open NumberField FiniteIdeles IntermediateField Filter Topology
noncomputable section
variable {F : Type} [Field F] [NumberField F] {ε : Quadratic (Galois F)}
local notation "Ω" => AlgebraicClosure F
local notation "E" => IntermediateField.fixedField ε.ker
local notation "G" => (AlgebraicClosure F ≃ₐ[IntermediateField.fixedField ε.ker] AlgebraicClosure F)

def overField (lc : IsLocallyConstant ε) : G ≃* ε.ker :=
  let H : ClosedSubgroup (Galois F) := ⟨ε.ker,lc.isClosed_fiber 1⟩
  let eq : (E).fixingSubgroup = ε.ker := InfiniteGalois.fixingSubgroup_fixedField H
  (fixingSubgroupEquiv (E)).symm.trans (MulEquiv.subgroupCongr eq)

theorem overField_apply (lc : IsLocallyConstant ε) (g : G) (x : Ω) :
    (overField lc g).val x = g x := rfl

theorem overField_continuous (lc : IsLocallyConstant ε) : Continuous (overField lc) := by
  apply continuous_induced_rng.mpr
  let f : G →* Galois F := ε.ker.subtype.comp (overField lc).toMonoidHom
  change Continuous f
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hu
  rw [map_one,krullTopology_mem_nhds_one_iff] at hu
  obtain ⟨M,hM,sub⟩ := hu
  let b := Module.finBasis F M
  have fix : ∀ᶠ g : G in 𝓝 1, ∀ i, f g (b i) = (b i).val := by
    apply eventually_all.mpr
    intro i
    exact (stabilizer_isOpen_of_isIntegral («K» := (E)) (b i).val).mem_nhds
      (show (1 : G) ∈ MulAction.stabilizer G (b i).val from Subgroup.one_mem _)
  filter_upwards [fix] with g hg
  apply sub
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  have e : (f g).toLinearMap.comp M.val.toLinearMap = M.val.toLinearMap := b.ext hg
  exact DFunLike.congr_fun e (⟨x,hx⟩ : M)

set_option maxHeartbeats 650000 in
theorem cyclic_extension (lc : IsLocallyConstant ε) {K : Subgroup ε.ker} [K.Normal]
    (op : IsOpen (K : Set ε.ker)) (cyc : IsCyclic (ε.ker ⧸ K)) :
    ∃ L : IntermediateField (E) (Ω), FiniteDimensional (E) L ∧ IsGalois (E) L ∧
      IsCyclic (L ≃ₐ[IntermediateField.fixedField ε.ker] L) ∧ Module.finrank (E) L = K.index ∧
      ∀ g : G, g ∈ L.fixingSubgroup ↔ overField lc g ∈ K := by
  let e := overField lc
  let J := K.comap e.toMonoidHom
  have opened : IsOpen (J : Set G) := op.preimage (overField_continuous lc)
  let H : ClosedSubgroup G := ⟨J,J.isClosed_of_isOpen opened⟩
  let L := fixedField J
  have eq : L.fixingSubgroup = J := InfiniteGalois.fixingSubgroup_fixedField H
  have fd : FiniteDimensional (E) L :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by rw [eq]; exact opened)
  have norm : J.Normal := Subgroup.normal_comap _
  have gal : IsGalois (E) L := (InfiniteGalois.normal_iff_isGalois _).mp (by rwa [eq])
  let iso := (QuotientGroup.congr K J e.symm (Subgroup.comap_equiv_eq_map_symm e K).symm).trans
    (InfiniteGalois.normalAutEquivQuotient H)
  refine ⟨L,fd,gal,isCyclic_of_surjective iso iso.surjective,?_,?_⟩
  · rw [finrank_eq_fixingSubgroup_index,eq]
    exact K.index_comap_of_surjective (f := e.toMonoidHom) e.surjective
  intro g
  rw [eq]
  rfl

end
end ACSP.TwoLines.Quadratic

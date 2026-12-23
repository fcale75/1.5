import ACSP.FlatFrameMaps

namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
set_option maxHeartbeats 2200000
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {p q : Z ⟶ Y} {g : Z ⟶ X}
  {M N : X.Modules} {U : X.Opens}


/-- Restrict an isomorphism on Y along a morphism over X. -/
def restrictIso (h : p ≫ f = g) (i : (pullback f).obj N ≅ (pullback f).obj M) :
    (pullback g).obj N ≅ (pullback g).obj M :=
  compositeIso h i (compositePull M h)

theorem restrictIso_symm (h : p ≫ f = g) (i : (pullback f).obj N ≅ (pullback f).obj M) :
    restrictIso h i.symm = (restrictIso h i).symm := by
  ext1
  simp [restrictIso,compositeIso]

theorem flat_descend_hom (sq : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (free : locallyFreeOne M) (i : (pullback f).obj N ≅ (pullback f).obj M)
    (eq : restrictIso (rfl : p ≫ f = p ≫ f) i = restrictIso sq.w.symm i) :
    ∃ j : N ⟶ M, (pullback f).map j = i.hom := by
  have h : alongSection i ≫ viaMap (rfl : p ≫ f = p ≫ f) M =
      alongSection i ≫ viaMap sq.w.symm M := by
    unfold viaMap
    rw [composite_along,composite_along]
    exact congrArg alongSection eq
  obtain ⟨j,hj⟩ := flat_factor sq free _ h
  refine ⟨j,?_⟩
  apply ((pullbackPushforwardAdjunction f).homEquiv N _).injective
  rw [Adjunction.homEquiv_unit]
  exact ((pullbackPushforwardAdjunction f).unit.naturality j).symm.trans hj

/-- Effective descent for isomorphisms between two given line bundles.
The comparison uses the full fiber product, including nilpotents. -/
theorem flat_descend_iso (sq : IsPullback p q f f) [IsAffineHom f] [Flat f] [Surjective f]
    (freeN : locallyFreeOne N) (freeM : locallyFreeOne M)
    (i : (pullback f).obj N ≅ (pullback f).obj M)
    (eq : restrictIso (rfl : p ≫ f = p ≫ f) i = restrictIso sq.w.symm i) :
    ∃! j : N ≅ M, (pullback f).mapIso j = i := by
  obtain ⟨a,ha⟩ := flat_descend_hom sq freeM i eq
  obtain ⟨b,hb⟩ := flat_descend_hom sq freeN i.symm (by
    rw [restrictIso_symm,restrictIso_symm,eq])
  have ab : a ≫ b = 𝟙 N := by
    apply flat_faithful f freeN
    rw [Functor.map_comp,(pullback f).map_id,ha,hb,Iso.symm_hom,Iso.hom_inv_id]
  have ba : b ≫ a = 𝟙 M := by
    apply flat_faithful f freeM
    rw [Functor.map_comp,(pullback f).map_id,ha,hb,Iso.symm_hom,Iso.inv_hom_id]
  refine ⟨⟨a,b,ab,ba⟩,?_,?_⟩
  · ext1
    exact ha
  · intro j hj
    ext1
    apply flat_faithful f freeM
    exact (congrArg Iso.hom hj).trans ha.symm

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap

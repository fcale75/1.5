import ACSP.FirstSpaceMaps

/-! # For an affine projection the degree one edge map is bijective -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Module
noncomputable section
variable {X Y : Scheme.{0}} {k A : Type} [Field k] [CommRing A] [Algebra k A]
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {L M N : X.Modules} {P : Y.Modules}
    {I : Type} [Fintype I]
set_option maxHeartbeats 1300000

variable [CharP k 2] {o : X} {s : X ⟶ X} {w : Y} {t : Y ⟶ Y}
    (D : Atlas X s o) (E : Atlas Y t w)

attribute [local instance] resolution_flasque image_flasque

theorem affine_pushed_class [IsAffineHom f] (van : affineAcyclic P) :
    Function.Bijective (pushedClass p D f (resolutionOne P)) := by
  let R := resolutionOne P
  let F := Scheme.Modules.pushforward f
  let S := R.map F
  have ex : R.ShortExact := resolutionOne_exact P
  have := ex.mono_f
  have : Mono S.f := F.map_mono R.f
  have exactS := ex.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
  have : TopCat.Presheaf.IsFlasque S.X₂.presheaf :=
    TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf f.base
  refine (pushQuotient p f R).bijective.comp
    ⟨sectionComparison_injective p D S exactS,sectionComparison_onto p D S exactS ?_⟩
  intro J
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp J.property.2
  have h : region D J.val = D.U i := by
    rw [hi]
    apply le_antisymm (iInf_le (fun j : ({i} : Finset X) => D.U j.val) ⟨i,by simp⟩)
    refine le_iInf fun j => ?_
    rw [Finset.mem_singleton.mp j.property]
  exact onto_affine ex van _ ((show IsAffineOpen (region D J.val) from
    h.symm ▸ D.affine i).preimage f)

theorem affine_first_bijective [IsAffineHom f] (over : f ≫ p = q)
    (van : affineAcyclic P) (u : L ⟶ (Scheme.Modules.pushforward f).obj P) [IsIso u] :
    Function.Bijective (pullFirstOver over D E van u) := by
  have bij : Function.Bijective (firstMap p D u) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨firstMap p D (inv u),?_,?_⟩
    · intro x
      rw [firstMap_comp,IsIso.hom_inv_id,firstMap_identity]
    · intro x
      rw [firstMap_comp,IsIso.inv_hom_id,firstMap_identity]
  subst q
  have h := (firstIdentification (f ≫ p) E P van).symm.bijective.comp
    ((affine_pushed_class (p := p) (f := f) D van).comp bij)
  exact h

end
end ACSP.Inversion.ProjectivePair.Cech

import ACSP.CechPushedClass

/-! # Direct image under a composite and the identity -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable {X Y : Scheme.{0}} {k : Type} [Field k]
    {o : X} {w : Y} {s : X ⟶ X} {v : Y ⟶ Y}
    (p : X ⟶ Spec (CommRingCat.of k)) (D : Atlas X s o) (E : Atlas Y v w)
    (f : Y ⟶ X) {R T : ShortComplex Y.Modules}

set_option maxHeartbeats 800000

variable {Z : Scheme.{0}} {g : Z ⟶ Y} {h : Z ⟶ X}
    {r : Z ⟶ Spec (CommRingCat.of k)} {A : ShortComplex Z.Modules}

theorem resolution_flasque (L : Y.Modules) :
    TopCat.Presheaf.IsFlasque (resolutionOne L).X₂.presheaf :=
  injective_module_flasque (Injective.under L)

theorem image_flasque (f : Y ⟶ X) (R : ShortComplex Y.Modules)
    [TopCat.Presheaf.IsFlasque R.X₂.presheaf] :
    TopCat.Presheaf.IsFlasque (R.map (Scheme.Modules.pushforward f)).X₂.presheaf :=
  TopCat.Presheaf.IsFlasque.pushforward_isFlasque R.X₂.presheaf f.base

attribute [local instance] resolution_flasque image_flasque

def combineImages (e : g ≫ f = h) :
    Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward f ≅ Scheme.Modules.pushforward h :=
  Scheme.Modules.pushforwardComp g f ≪≫ Scheme.Modules.pushforwardCongr e

theorem combined_global (e : g ≫ f = h) (N : Z.Modules) (v : Γ(N,⊤)) :
    ((combineImages f e).hom.app N).app ⊤ v = v := by
  change N.presheaf.map (𝟙 (Opposite.op ⊤)) v = v
  rw [N.presheaf.map_id]
  rfl

theorem combined_quotient (e : g ≫ f = h) (hg : g ≫ f ≫ p = r) (hh : h ≫ p = r)
    (z : sectionQuotient p ((A.map (Scheme.Modules.pushforward g)).map
      (Scheme.Modules.pushforward f))) :
    changeStructureMap hg A (pushQuotient (f ≫ p) g A
      (pushQuotient p f (A.map (Scheme.Modules.pushforward g)) z)) =
    changeStructureMap hh A (pushQuotient p h A
      (quotientMap p (A.mapNatTrans (combineImages f e).hom) z)) := by
  let B := (A.map (Scheme.Modules.pushforward g)).map (Scheme.Modules.pushforward f)
  obtain ⟨v,rfl⟩ := (onSections p B.g ⊤).range.mkQ_surjective z
  refine (changeStructureMap_mk (R := A) hg v).trans ?_
  refine Eq.trans ?_ (changeStructureMap_mk (R := A) hh
    (((combineImages f e).hom.app A.X₃).app ⊤ v)).symm
  exact congrArg (onSections r A.g ⊤).range.mkQ (combined_global f e A.X₃ v).symm

variable [CharP k 2]

theorem combined_class [TopCat.Presheaf.IsFlasque A.X₂.presheaf]
    (e : g ≫ f = h) (hg : g ≫ f ≫ p = r) (hh : h ≫ p = r)
    (z : firstCohomology p D ((Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pushforward g).obj A.X₁))) :
    changeStructureMap hg A (pushQuotient (f ≫ p) g A
      (pushedClass p D f (A.map (Scheme.Modules.pushforward g)) z)) =
    changeStructureMap hh A (pushedClass p D h A
      (firstMap p D ((combineImages f e).hom.app A.X₁) z)) := by
  let B := (A.map (Scheme.Modules.pushforward g)).map (Scheme.Modules.pushforward f)
  let m := A.mapNatTrans (combineImages f e).hom
  have : TopCat.Presheaf.IsFlasque (A.map (Scheme.Modules.pushforward g ⋙
      Scheme.Modules.pushforward f)).X₂.presheaf := image_flasque f
        (A.map (Scheme.Modules.pushforward g))
  exact (combined_quotient p f (A := A) e hg hh (sectionComparison p D B z)).trans
    (congrArg (fun w => changeStructureMap hh A (pushQuotient p h A w))
      (sectionComparison_natural p D m z).symm)

theorem identity_class {U : ShortComplex X.Modules}
    [TopCat.Presheaf.IsFlasque U.X₂.presheaf]
    (z : firstCohomology p D ((Scheme.Modules.pushforward (𝟙 X)).obj U.X₁)) :
    changeStructureMap (Category.id_comp p) U (pushedClass p D (𝟙 X) U z) =
      sectionComparison p D U (firstMap p D ((Scheme.Modules.pushforwardId X).hom.app U.X₁) z) := by
  let m := U.mapNatTrans (Scheme.Modules.pushforwardId X).hom
  have : TopCat.Presheaf.IsFlasque (U.map (𝟭 X.Modules)).X₂.presheaf :=
    ‹TopCat.Presheaf.IsFlasque U.X₂.presheaf›
  refine Eq.trans ?_ (sectionComparison_natural p D m z).symm
  let V := U.map (Scheme.Modules.pushforward (𝟙 X))
  generalize hv : sectionComparison p D V z = w
  change changeStructureMap (Category.id_comp p) U
    (pushQuotient p (𝟙 X) U (sectionComparison p D V z)) = _
  rw [hv]
  obtain ⟨v,rfl⟩ := (onSections p V.g ⊤).range.mkQ_surjective w
  exact changeStructureMap_mk (R := U) (Category.id_comp p) v

end
end ACSP.Inversion.ProjectivePair.Cech


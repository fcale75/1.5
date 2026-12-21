import ACSP.OddFirstInjection

/-! # Composition of maps to direct images

All the maps of schemes in the tower are endomorphisms of one scheme.
Write the composite over a named endomorphism using an equality of maps.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {f g h j r s : X ⟶ X} {L M N P : X.Modules}

set_option maxHeartbeats 800000

def overComp (e : g ≫ f = h) (a : L ⟶ (pushforward f).obj M)
    (b : M ⟶ (pushforward g).obj N) : L ⟶ (pushforward h).obj N :=
  a ≫ (pushforward f).map b ≫ (combineImages f e).hom.app N

theorem combine_app (e : g ≫ f = h) (M : X.Modules) (U : X.Opens) :
    ((combineImages f e).hom.app M).app U =
      M.presheaf.map (eqToHom (show h ⁻¹ᵁ U = g ⁻¹ᵁ (f ⁻¹ᵁ U) by subst h; rfl)).op := by
  subst h
  rfl

theorem combine_assoc (e : g ≫ f = h) (d : j ≫ g = r)
    (a : j ≫ h = s) (b : r ≫ f = s) (P : X.Modules) :
    (combineImages f e).hom.app ((pushforward j).obj P) ≫
        (combineImages h a).hom.app P =
      (pushforward f).map ((combineImages g d).hom.app P) ≫
        (combineImages f b).hom.app P := by
  subst h r s
  apply Scheme.Modules.hom_ext
  intro U
  rfl

theorem overComp_assoc (e : g ≫ f = h) (d : j ≫ g = r)
    (u : j ≫ h = s) (v : r ≫ f = s) (a : L ⟶ (pushforward f).obj M)
    (b : M ⟶ (pushforward g).obj N) (c : N ⟶ (pushforward j).obj P) :
    overComp u (overComp e a b) c = overComp v a (overComp d b c) := by
  have natural : (combineImages f e).hom.app N ≫ (pushforward h).map c =
      (pushforward f).map ((pushforward g).map c) ≫
        (combineImages f e).hom.app ((pushforward j).obj P) :=
    ((combineImages f e).hom.naturality c).symm
  unfold overComp
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc ((combineImages f e).hom.app N),natural,Category.assoc,
    combine_assoc e d u v]

theorem overComp_id (a : L ⟶ (pushforward f).obj M) :
    overComp (Category.id_comp f) a ((pushforwardId X).inv.app M) = a := by
  have h : (pushforward f).map ((pushforwardId X).inv.app M) ≫
      (combineImages f (Category.id_comp f)).hom.app M = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Hom.comp_app,combine_app,Hom.id_app]
    change 𝟙 _ ≫ M.presheaf.map (𝟙 _) = 𝟙 _
    rw [Category.id_comp,M.presheaf.map_id]
  erw [overComp,h,Category.comp_id]

end
end ACSP.Inversion.ProjectivePair.Cech


import ACSP.CechSquareTransition

/-! # Pulling back a map into a direct image along a commuting square -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
    {L : X.Modules} {N : Z.Modules}
set_option maxHeartbeats 900000

def lift (e : g ≫ f = h) (a : L ⟶ (pushforward h).obj N) :
    (pullback f).obj L ⟶ (pushforward g).obj N :=
  ((pullbackPushforwardAdjunction f).homEquiv _ _).symm (a ≫ (combineImages f e).inv.app N)

theorem chain_lift (e : g ≫ f = h) (a : L ⟶ (pushforward h).obj N) :
    chain e (pull f L) (lift e a) = a := by
  have eq := ((pullbackPushforwardAdjunction f).homEquiv L ((pushforward g).obj N)).apply_symm_apply
    (a ≫ (combineImages f e).inv.app N)
  rw [Adjunction.homEquiv_unit] at eq
  unfold chain
  rw [← Category.assoc,show pull f L ≫ (pushforward f).map (lift e a) = _ from eq,
    Category.assoc,Iso.inv_hom_id_app,Category.comp_id]

variable {M : Y.Modules}

theorem chain_left_id (a : L ⟶ (pushforward f).obj M) :
    chain (Category.comp_id f) ((pushforwardId X).inv.app L) a = a := by
  apply Scheme.Modules.hom_ext
  intro U
  rw [chain,Hom.comp_app,Hom.comp_app]
  change 𝟙 _ ≫ a.app U ≫ M.presheaf.map (𝟙 _) = a.app U
  erw [Category.id_comp,M.presheaf.map_id,Category.comp_id]

theorem chain_right_id (a : L ⟶ (pushforward f).obj M) :
    chain (Category.id_comp f) a ((pushforwardId Y).inv.app M) = a := by
  have h : (pushforward f).map ((pushforwardId Y).inv.app M) ≫
      (combineImages f (Category.id_comp f)).hom.app M = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    change 𝟙 _ ≫ M.presheaf.map (𝟙 _) = 𝟙 _
    rw [Category.id_comp,M.presheaf.map_id]
  erw [chain,h,Category.comp_id]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain

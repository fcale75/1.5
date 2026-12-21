import ACSP.BundleTransition

/-! # A morphism fixing the point acts on its direct image -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X Z : Scheme.{0}} {z : Z ⟶ X} {f g h : X ⟶ X} {L : X.Modules}
    {N : Z.Modules}

set_option maxHeartbeats 800000

namespace PointImage

def act (e : z ≫ f = z) (N : Z.Modules) :
    (pushforward z).obj N ⟶ (pushforward f).obj ((pushforward z).obj N) :=
  (combineImages f e).inv.app N

theorem act_global (e : z ≫ f = z) (v : Γ(N,⊤)) : (act e N).app ⊤ v = v := by
  have h := (combineImages f e).inv_hom_id_app N
  have a := congrArg (fun b : (pushforward z).obj N ⟶ (pushforward z).obj N => b.app ⊤ v) h
  change ((combineImages f e).hom.app N).app ⊤ ((act e N).app ⊤ v) = v at a
  exact (combined_global f e N ((act e N).app ⊤ v)).symm.trans a

theorem assoc (d : g ≫ f = h) (u : z ≫ g = z) (v : z ≫ f = z) (w : z ≫ h = z)
    (N : Z.Modules) :
    (combineImages f d).hom.app ((pushforward z).obj N) ≫
        (combineImages h w).hom.app N =
      (pushforward f).map ((combineImages g u).hom.app N) ≫
        (combineImages f v).hom.app N := by
  have gen {a b : Z ⟶ X} (ua : z ≫ g = a) (va : a ≫ f = b) (wb : z ≫ h = b) :
      (combineImages f d).hom.app ((pushforward z).obj N) ≫
          (combineImages h wb).hom.app N =
        (pushforward f).map ((combineImages g ua).hom.app N) ≫
          (combineImages f va).hom.app N := by
    subst h a b
    apply Scheme.Modules.hom_ext
    intro U
    rfl
  exact gen u v w

theorem act_comp (d : g ≫ f = h) (u : z ≫ g = z) (v : z ≫ f = z) (w : z ≫ h = z)
    (N : Z.Modules) :
    overComp d (act v N) (act u N) = act w N := by
  apply (cancel_mono ((combineImages h w).hom.app N)).mp
  unfold overComp act
  rw [Category.assoc,Category.assoc,assoc d u v w,← Category.assoc ((pushforward f).map _),
    ← Functor.map_comp,Iso.inv_hom_id_app,CategoryTheory.Functor.map_id,Category.id_comp,
    Iso.inv_hom_id_app,Iso.inv_hom_id_app]

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech


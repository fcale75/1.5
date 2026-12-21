import ACSP.OpenFrameExtension

/-! # An isomorphism defined by compatible maps on the subopens -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X : Scheme.{0}} {M N : X.Modules} {U V W : X.Opens}
set_option maxHeartbeats 1200000

structure LocalIso (M N : X.Modules) (U : X.Opens) where
  map : ∀ V ≤ U, Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V)
  natural : ∀ {V W} (h : V ≤ U) (b : W ≤ V) (x : Γ(M,V)),
    map W (b.trans h) (res M b x) = res N b (map V h x)
  bij : ∀ V (h : V ≤ U), Function.Bijective (map V h)

namespace LocalIso
variable (A : LocalIso M N U)

theorem inside (V : U.toScheme.Opens) : U.ι ''ᵁ V ≤ U :=
  (U.ι.image_le_opensRange V).trans (by simp)

def localApp (V : U.toScheme.Opens) : Γ(M.restrict U.ι,V) →ₗ[Γ(U.toScheme,V)] Γ(N.restrict U.ι,V) where
  toFun := A.map _ (inside V)
  map_add' := map_add _
  map_smul' r x := map_smul (A.map _ (inside V)) ((U.ι.appIso V).inv r) (show Γ(M,U.ι ''ᵁ V) from x)

def restricted : M.restrict U.ι ⟶ N.restrict U.ι :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => by
      let m := ModuleCat.ofHom (A.localApp V.unop)
      exact m
    naturality := by
      intro V W i
      ext x
      exact A.natural (inside V.unop) (U.ι.image_mono (leOfHom i.unop)) x }⟩

instance restricted_isIso : IsIso A.restricted := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact A.bij _ (inside V)

def iso : onOpen M U ≅ onOpen N U :=
  (Scheme.Modules.pushforward U.ι).mapIso (asIso A.restricted)

theorem iso_apply (x : Γ(M,U)) :
    A.iso.hom.app U ((toOpen M U).app U x) = (toOpen N U).app U (A.map U le_rfl x) :=
  A.natural le_rfl (U.ι.image_preimage_le U) x

end LocalIso
end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap

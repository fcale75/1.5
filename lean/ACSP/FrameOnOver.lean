import ACSP.QuasicoherentAffineVanishing
import ACSP.LineActionDescent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # A frame gives a trivialization on the site over its open -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TopCat Opposite TopCat.Presheaf
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens}
open SheafOfModules CategoryTheory.Limits
variable {M : X.Modules} {e : Γ(M,U)}
set_option maxHeartbeats 1300000

def frameMap (e : Γ(M,U)) : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶ M.over U :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => by
      let m := ModuleCat.ofHom (LinearMap.toSpanSingleton Γ(X,V.unop.left) Γ(M,V.unop.left)
        (res M (leOfHom V.unop.hom) e))
      exact m
    naturality := by
      intro V W i
      apply ConcreteCategory.hom_ext
      intro r
      let a := leOfHom V.unop.hom
      let b := leOfHom i.unop.left
      change X.presheaf.map (homOfLE b).op r • res M (b.trans a) e =
        res M b ((show Γ(X,V.unop.left) from r) • (show Γ(M,V.unop.left) from res M a e))
      unfold res
      rw [M.map_smul,SectionProduct.restrict_twice] }⟩

theorem frameMap_iso (h : FrameOn M U e) : IsIso (frameMap (M := M) e) := by
  let F := SheafOfModules.forget (X.ringCatSheaf.over U) ⋙ PresheafOfModules.toPresheaf _
  rw [← isIso_iff_of_reflects_iso _ F,NatTrans.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact h V.unop.left (leOfHom V.unop.hom)

def frameGenerator (h : FrameOn M U e) :
    SheafOfModules.free Unit ≅ M.over U :=
  have := frameMap_iso h
  (coproductUniqueIso (fun _ : Unit => SheafOfModules.unit (X.ringCatSheaf.over U))) ≪≫
    asIso (frameMap e)

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap


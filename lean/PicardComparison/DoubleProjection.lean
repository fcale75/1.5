import DoubleQuotient
import ACSP.FrameTorsorDescent
import ACSP.LineFrameExpansion
import ACSP.LineAtlasGlue
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapBasisExtension

/-! # The projection formula for a map from the direct image of functions

Extend a linear form on the direct image of functions to coefficients
in any invertible sheaf. Its formula in a frame is independent of the frame.
-/
namespace ACSP.Polarization.DoubleCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Inversion Inversion.ProjectivePair.Cech LocalFrameMap
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Module.MapBasisExtension
noncomputable section
set_option maxHeartbeats 2800000
variable {X Y : Scheme.{0}} (f : Y ⟶ X) {L : X.Modules} {U V : X.Opens}

theorem gen {e : Γ(L,U)} (fr : FrameOn L U e) : TensorFrame.Generator Γ(X,U) e := by
  have h := fr U le_rfl
  rw [LineAtlas.restrict_id] at h
  exact h

def times (e : Γ(L,U)) : Γ(direct f,U) →ₗ[Γ(X,U)] Γ(directImage L f,U) where
  toFun r := (show Γ(Y,f ⁻¹ᵁ U) from r) • pullSection f L U e
  map_add' r s := add_smul (show Γ(Y,f ⁻¹ᵁ U) from r) (show Γ(Y,f ⁻¹ᵁ U) from s) (pullSection f L U e)
  map_smul' a r := mul_smul (f.app U a) (show Γ(Y,f ⁻¹ᵁ U) from r) (pullSection f L U e)

theorem times_bij {e : Γ(L,U)} (fr : FrameOn L U e) :
    Function.Bijective (times f e) := pull_generator f fr

theorem times_change (e : Γ(L,U)) (a : Γ(X,U)) (r : Γ(direct f,U)) :
    times f (a • e) r = times f e (a • r) := by
  change (show Γ(Y,f ⁻¹ᵁ U) from r) • pullSection f L U (a • e) =
    (f.app U a * (show Γ(Y,f ⁻¹ᵁ U) from r)) • pullSection f L U e
  rw [LocalFrameMap.pull_smul,mul_smul,smul_comm]

theorem times_res (e : Γ(L,U)) (r : Γ(direct f,U)) (j : V ≤ U) :
    LocalFrameMap.res (directImage L f) j (times f e r) =
      times f (LocalFrameMap.res L j e) (LocalFrameMap.res (direct f) j r) := by
  let h : f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U := fun _ m => j m
  change ((Scheme.Modules.pullback f).obj L).presheaf.map (homOfLE h).op
    ((show Γ(Y,f ⁻¹ᵁ U) from r) • pullSection f L U e) =
    Y.presheaf.map (homOfLE h).op (show Γ(Y,f ⁻¹ᵁ U) from r) •
      pullSection f L V (LocalFrameMap.res L j e)
  rw [Scheme.Modules.map_smul]
  exact congrArg (fun s : Γ((Scheme.Modules.pullback f).obj L,f ⁻¹ᵁ V) =>
    Y.presheaf.map (homOfLE h).op (show Γ(Y,f ⁻¹ᵁ U) from r) • s)
    (LocalFrameMap.naturality (pull f L) j e).symm

variable (p : direct f ⟶ functions X)

def coeff {e : Γ(L,U)} (fr : FrameOn L U e) :
    Γ(directImage L f,U) →ₗ[Γ(X,U)] Γ(L,U) :=
  let u : Γ(direct f,U) →ₗ[Γ(X,U)] Γ(X,U) :=
    { toFun := p.app U
      map_add' := map_add (p.app U).hom
      map_smul' := fun a r => p.app_smul a r }
  (LinearMap.toSpanSingleton Γ(X,U) Γ(L,U) e).comp
    (u.comp (LinearEquiv.ofBijective (times f e) (times_bij f fr)).symm.toLinearMap)

theorem coeff_apply {e : Γ(L,U)} (fr : FrameOn L U e) (x : Γ(L,U))
    (r : Γ(direct f,U)) :
    coeff f p fr (times f x r) = (show Γ(X,U) from p.app U r) • x := by
  obtain ⟨a,rfl⟩ := (gen fr).2 x
  rw [times_change]
  let t := LinearEquiv.ofBijective (times f e) (times_bij f fr)
  change (show Γ(X,U) from p.app U (t.symm (t (a • r)))) • e =
    (show Γ(X,U) from p.app U r) • a • e
  rw [t.symm_apply_apply,p.app_smul]
  exact (mul_smul a (show Γ(X,U) from p.app U r) e).trans (smul_comm _ _ _)

abbrev Charts (L : X.Modules) := Σ U : X.Opens, {e : Γ(L,U) // FrameOn L U e}

theorem charts_basis (free : locallyFreeOne L) :
    Opens.IsBasis (Set.range (fun c : Charts L => c.1)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro U x hx
  obtain ⟨V,hv,e,fr⟩ := free x
  exact ⟨U ⊓ V,⟨⟨_,_,PointFrames.frame_restrict fr inf_le_right⟩,rfl⟩,⟨hx,hv⟩,inf_le_left⟩

def charts (L : X.Modules) :
    ModuleBasisMap (fun c : Charts L => c.1) (directImage L f) L where
  app i := coeff f p i.2.2
  naturality i j h s := by
    obtain ⟨r,rfl⟩ := (times_bij f j.2.2).surjective s
    change coeff f p i.2.2 (LocalFrameMap.res _ h (times f j.2.1 r)) =
      LocalFrameMap.res L h (coeff f p j.2.2 (times f j.2.1 r))
    rw [times_res,coeff_apply,coeff_apply,LocalFrameMap.naturality]
    exact (L.map_smul (homOfLE h) (show Γ(X,j.1) from p.app j.1 r) j.2.1).symm

def project (free : locallyFreeOne L) : directImage L f ⟶ L :=
  (charts f p L).extend (charts_basis free)

theorem project_apply (free : locallyFreeOne L) {e : Γ(L,U)} (fr : FrameOn L U e)
    (r : Γ(direct f,U)) :
    (project f p free).app U (times f e r) = (show Γ(X,U) from p.app U r) • e :=
  ((charts f p L).extend_app (charts_basis free) ⟨U,e,fr⟩ _).trans (coeff_apply f p fr e r)

end
end ACSP.Polarization.DoubleCover
#print axioms ACSP.Polarization.DoubleCover.project_apply

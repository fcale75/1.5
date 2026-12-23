import ACSP.SnapperSingle
import ACSP.LineAtlasGlue
namespace ACSP.Polarization.Snapper
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Inversion.ProjectivePair.Cech
noncomputable section
set_option maxHeartbeats 1600000
variable {X : Scheme.{0}} {M N L : X.Modules}

open LocalFrameMap

def multiply (T : TensorPairing M N L) (s : Γ(N,⊤)) : M ⟶ L :=
  show SheafOfModules.Hom _ _ from ⟨{
    app := fun V => ModuleCat.ofHom ((T.mul V.unop).flip
      (LocalFrameMap.res N le_top s))
    naturality := by
      intro V W i
      ext x
      have eq := T.natural (leOfHom i.unop) x (LocalFrameMap.res N le_top s)
      rw [LineAtlas.restrict_twice] at eq
      exact eq }⟩

theorem multiply_app (T : TensorPairing M N L) (s : Γ(N,⊤)) (V : X.Opens) (x : Γ(M,V)) :
    (multiply T s).app V x = T.mul V x (LocalFrameMap.res N le_top s) := rfl

theorem exchange {P : X.Modules} (T : TensorPairing M N L) (S : TensorPairing L N P)
    (line : locallyFreeOne N) (s t : Γ(N,⊤)) :
    multiply T s ≫ multiply S t = multiply T t ≫ multiply S s := by
  choose v mem e fr using line
  have cov : LineAtlas.Covers v := fun x => ⟨x,mem x⟩
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  apply LineAtlas.ext cov
  intro i V h a
  rw [← LocalFrameMap.naturality,← LocalFrameMap.naturality]
  let y := LocalFrameMap.res M h x
  change (multiply S t).app V ((multiply T s).app V y) =
    (multiply S s).app V ((multiply T t).app V y)
  obtain ⟨c,hc⟩ := (fr i V a).2 (LocalFrameMap.res N le_top s)
  obtain ⟨d,hd⟩ := (fr i V a).2 (LocalFrameMap.res N le_top t)
  dsimp only at hc hd
  simp only [multiply_app,← hc,← hd,map_smul,LinearMap.smul_apply,← mul_smul,mul_comm c d]

theorem multiply_near {U : X.Opens} (T : TensorPairing M N L) (s : Γ(N,⊤))
    (h : FrameOn N U (LocalFrameMap.res N le_top s)) {W : X.Opens} (a : W ≤ U) :
    Function.Bijective ((multiply T s).app W) := by
  apply T.frame
  intro V b
  rw [LineAtlas.restrict_twice]
  have e := h V (b.trans a)
  rw [LineAtlas.restrict_twice] at e
  exact e

end
end ACSP.Polarization.Snapper

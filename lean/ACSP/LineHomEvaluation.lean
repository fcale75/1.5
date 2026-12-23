import ACSP.LineHomSheaf
import ACSP.LineClassesFunctor

/-! # Evaluation gives the quotient of two line bundles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineHom

open LineAtlas

def evaluate (M N : X.Modules) (U : X.Opens) :
    Sec M N U →ₗ[Γ(X,U)] Γ(M,U) →ₗ[Γ(X,U)] Γ(N,U) where
  toFun f := f.val ⟨U,le_rfl⟩
  map_add' _ _ := rfl
  map_smul' r f := by
    change scalar (le_refl U) r • f.val ⟨U,le_rfl⟩ = r • f.val ⟨U,le_rfl⟩
    rw [scalar_id]

theorem on_generator {y : Γ(M,U)} (h : LocalFrameMap.FrameOn M U y) :
    Function.Bijective (fun f : Sec M N U => evaluate M N U f y) := by
  constructor
  · intro f g e
    apply section_ext
    intro V a
    ext x
    obtain ⟨r,rfl⟩ := (h V a).2 x
    change f.val ⟨V,a⟩ (r • LocalFrameMap.res M a y) = g.val ⟨V,a⟩ (r • LocalFrameMap.res M a y)
    rw [map_smul,map_smul,← restrict_compatible le_rfl f a y,
      ← restrict_compatible le_rfl g a y]
    exact congrArg (fun z : Γ(N,U) => r • LocalFrameMap.res N a z) e
  intro t
  let f : Sec M N U := ⟨fun V => localMap h t V.property,
    fun _ a _ b x => localMap_res h t a b x⟩
  refine ⟨f,?_⟩
  have e := localMap_apply h t le_rfl 1
  rw [one_smul,one_smul,restrict_id,restrict_id] at e
  exact e

def evaluation (M N : X.Modules) : TensorPairing (homBundle M N) M N where
  mul := evaluate M N
  natural h f y := (restrict_compatible le_rfl f h y).symm
  frame _ h := on_generator h

theorem line (m : locallyFreeOne M) (n : locallyFreeOne N) :
    locallyFreeOne (homBundle M N) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩⟩ := common m n
  obtain ⟨C,_⟩ := divide (evaluation M N) A B
  intro x
  obtain ⟨i,hi⟩ := cov x
  exact ⟨_,hi,_,C.basis i⟩

theorem quotients (X : Scheme.{0}) : LineClasses.Quotients X :=
  fun A B => ⟨⟨_,line B.line A.line⟩,⟨evaluation B.obj A.obj⟩⟩

def picardGroupFunctor : PicardFunctor := LineClasses.picard quotients

end LineHom
end
end ACSP.Inversion.ProjectivePair.Cech

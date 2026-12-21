import ACSP.OpenFrameExtension
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Sections of a pullback of sheaves of modules -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens} {L M N : X.Modules}
set_option maxHeartbeats 1000000

namespace TwoCharts

abbrev sections (X : Scheme.{0}) (U : X.Opens) : X.Modules ⥤ Type :=
  Scheme.Modules.toPresheaf X ⋙ (CategoryTheory.evaluation _ Ab).obj (.op U) ⋙ forget Ab

theorem preserves (U : X.Opens) : PreservesLimits (sections X U) := by
    have : PreservesLimits ((CategoryTheory.evaluation X.Opensᵒᵖ Ab.{0}).obj (.op U) ⋙ forget Ab) :=
      comp_preservesLimits ((CategoryTheory.evaluation X.Opensᵒᵖ Ab.{0}).obj (.op U)) (forget Ab)
    exact comp_preservesLimits (Scheme.Modules.toPresheaf X)
      ((CategoryTheory.evaluation X.Opensᵒᵖ Ab.{0}).obj (.op U) ⋙ forget Ab)

theorem fst_bijective (f : M ⟶ N) (g : L ⟶ N) (hg : Function.Bijective (g.app U)) :
    Function.Bijective ((pullback.fst f g).app U) := by
  have := preserves U
  have h := (IsPullback.of_hasPullback f g).map (sections X U)
  have hi : IsIso ((sections X U).map g) := (CategoryTheory.isIso_iff_bijective _).mpr hg
  exact (CategoryTheory.isIso_iff_bijective _).mp (h.isIso_fst_of_isIso hi)

theorem snd_bijective (f : M ⟶ N) (g : L ⟶ N) (hf : Function.Bijective (f.app U)) :
    Function.Bijective ((pullback.snd f g).app U) := by
  have := preserves U
  have h := (IsPullback.of_hasPullback f g).map (sections X U)
  have hi : IsIso ((sections X U).map f) := (CategoryTheory.isIso_iff_bijective _).mpr hf
  exact (CategoryTheory.isIso_iff_bijective _).mp (h.isIso_snd_of_isIso hi)

end TwoCharts
end
end ACSP.Inversion.ProjectivePair.Cech

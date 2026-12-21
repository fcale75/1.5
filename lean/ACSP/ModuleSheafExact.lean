import ACSP.FlasqueCohomology
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits

/-! # Forgetting the module structure preserves short exact sequences -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section

open CategoryTheory.Limits

def additiveSheaf (Y : Scheme.{0}) : Y.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{0} Y :=
  SheafOfModules.toSheaf Y.ringCatSheaf

instance additiveSheaf_limits (Y : Scheme.{0}) : PreservesFiniteLimits (additiveSheaf Y) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.toSheaf.{0} Y.ringCatSheaf))

theorem forget_colimits (Y : Scheme.{0}) :
    PreservesColimitsOfSize.{0,0} (SheafOfModules.toSheaf.{0} Y.ringCatSheaf) := by
  let A := PresheafOfModules.sheafificationAdjunction (R := Y.ringCatSheaf)
    (𝟙 Y.ringCatSheaf.obj)
  apply (A.preservesColimitsOfSize_iff _).mpr
  exact comp_preservesColimits (PresheafOfModules.toPresheaf.{0} Y.ringCatSheaf.obj)
    (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})

instance additiveSheaf_colimits (Y : Scheme.{0}) : PreservesFiniteColimits (additiveSheaf Y) := by
  have : PreservesColimitsOfSize.{0,0} (additiveSheaf Y) := forget_colimits Y
  infer_instance

theorem additive_exact {Y : Scheme.{0}} {S : ShortComplex Y.Modules}
    (ex : S.ShortExact) : (S.map (additiveSheaf Y)).ShortExact :=
  ex.map_of_exact _

end
end ACSP.Inversion.ProjectivePair.Cech

import ACSP.ChartGenericLine

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

namespace Generic
variable (A : LineAtlas L W) (o : ι) [Nonempty (W o)]

theorem injective_of_cover [Nonempty U] (h : LineAtlas.Covers W) :
    Function.Injective (read A o U) := by
  intro x y same
  have eq : LocalFrameMap.res L (inf_le_left : U ⊓ W o ≤ U) x =
      LocalFrameMap.res L inf_le_left y := by
    apply (A.coord (i := o) inf_le_right).injective
    exact @Scheme.germToFunctionField_injective X _ _ (inf_ne U (W o)) _ _ same
  apply LineAtlas.ext h
  intro i V a b
  have ne := Set.nonempty_coe_sort.mp (inferInstance : Nonempty (W o))
  apply LineExtension.determined (A.basis i) b ne
  have t := congrArg (LocalFrameMap.res L (inf_le_inf a (le_refl (W o)))) eq
  rw [LineAtlas.restrict_twice,LineAtlas.restrict_twice] at t ⊢
  exact t

end Generic
end
end ACSP.Polarization.Finiteness

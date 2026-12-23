import ACSP.ChartLineCover
import ACSP.ValuationChartAlgebra

namespace ACSP.Polarization.Finiteness
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem PointFrames
noncomputable section
set_option maxHeartbeats 1800000
variable {X : Scheme.{0}} {L H : X.Modules} {U V : X.Opens}
    {B : Type} [AddCommGroup B] {Q : PicardSystem X B} {a : B}

variable [AlgebraicGeometry.IsIntegral X] {ι : Type} {W : ι → X.Opens}

theorem inf_ne (U V : X.Opens) [a : Nonempty U] [b : Nonempty V] :
    Nonempty ↥((U ⊓ V : X.Opens) : Set X) :=
  (nonempty_preirreducible_inter U.isOpen V.isOpen (Set.nonempty_coe_sort.mp a)
    (Set.nonempty_coe_sort.mp b)).to_subtype

theorem germ_res [Nonempty U] [Nonempty V] (h : V ≤ U) (f : Γ(X,U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op f) = X.germToFunctionField U f := by
  unfold Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply,X.presheaf.germ_res]

namespace Generic
variable (A : LineAtlas L W) (o : ι) [Nonempty (W o)]


def read (U : X.Opens) [Nonempty U] (x : Γ(L,U)) : X.functionField :=
  @Scheme.germToFunctionField X _ (U ⊓ W o) (inf_ne U (W o)) (A.coord (i := o) inf_le_right
    (LocalFrameMap.res L inf_le_left x))

theorem restrict [Nonempty U] [Nonempty V] (h : V ≤ U) (x : Γ(L,U)) :
    read A o V (LocalFrameMap.res L h x) = read A o U x := by
  let j : V ⊓ W o ≤ U ⊓ W o := inf_le_inf h le_rfl
  unfold read
  rw [← @germ_res X _ _ _ (inf_ne U (W o)) (inf_ne V (W o)) j,← A.coord_res,LineAtlas.restrict_twice,LineAtlas.restrict_twice]

theorem add [Nonempty U] (x y : Γ(L,U)) :
    read A o U (x + y) = read A o U x + read A o U y := by
  simp only [read,map_add]

theorem smul [Nonempty U] (b : Γ(X,U)) (x : Γ(L,U)) :
    read A o U (b • x) = X.germToFunctionField U b * read A o U x := by
  unfold read LocalFrameMap.res
  rw [L.map_smul,map_smul,smul_eq_mul,map_mul,@germ_res X U _ _ _ (inf_ne U (W o))]

end Generic

end
end ACSP.Polarization.Finiteness

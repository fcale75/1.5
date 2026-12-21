import ACSP.ChartPullback
import ACSP.LineFrameExpansion

/-! # Restriction to an overlap followed by multiplication by a unit -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {U V W : X.Opens} {L M N : X.Modules}
set_option maxHeartbeats 1000000

namespace TwoCharts

abbrev chart (U : X.Opens) := onOpen (functions X) U

def frame (U : X.Opens) : Γ(chart U,U) := (toOpen (functions X) U).app U (constantOne U)

theorem frame_on (U : X.Opens) : LocalFrameMap.FrameOn (chart U) U (frame U) :=
  toOpen_frame (functions_frame U)

def arrow (i : W ≤ U) (t : Γ(X,W)) : chart U ⟶ chart W :=
  LocalFrameMap.lift (PointFrames.frame_restrict (frame_on U) i)
    (t • frame W) (onOpen_local (functions X) W)

theorem arrow_frame (i : W ≤ U) (t : Γ(X,W)) :
    (arrow i t).app W (LocalFrameMap.res (chart U) i (frame U)) = t • frame W :=
  LocalFrameMap.lift_val (PointFrames.frame_restrict (frame_on U) i)
    (t • frame W) (onOpen_local (functions X) W)

theorem arrow_inside (i : W ≤ U) {t : Γ(X,W)} (ht : IsUnit t) (v : V ≤ W) :
    Function.Bijective ((arrow i t).app V) := by
  let a := LocalFrameMap.res (chart U) i (frame U)
  let u := X.presheaf.map (homOfLE v).op t
  have hu : IsUnit u := ht.map _
  have src : Function.Bijective (fun c : Γ(X,V) => c • LocalFrameMap.res (chart U) v a) :=
    PointFrames.frame_restrict (frame_on U) i V v
  refine (Function.Bijective.of_comp_iff _ src).mp ?_
  have eq : ((arrow i t).app V) ∘ (fun c : Γ(X,V) => c • LocalFrameMap.res (chart U) v a) =
      (fun c : Γ(X,V) => c • LocalFrameMap.res (chart W) v (frame W)) ∘ (· * u) := by
    funext c
    simp only [Function.comp_apply,Scheme.Modules.Hom.app_smul]
    rw [LocalFrameMap.naturality (arrow i t) v a]
    unfold a
    rw [arrow_frame]
    unfold LocalFrameMap.res
    rw [Scheme.Modules.map_smul,mul_smul]
  rw [eq]
  exact (frame_on W V v).comp (IsUnit.isUnit_iff_mulRight_bijective.mp hu)

theorem arrow_bijective (i : W ≤ U) {t : Γ(X,W)} (ht : IsUnit t)
    (sub : V ⊓ U ≤ W) : Function.Bijective ((arrow i t).app V) := by
  have le : V ⊓ W ≤ U := inf_le_right.trans i
  have b : Function.Bijective (LocalFrameMap.res (chart U) (inf_le_left : V ⊓ W ≤ V)) := by
    have eq : V ⊓ W = V ⊓ U := le_antisymm (le_inf inf_le_left le) (le_inf inf_le_left sub)
    exact (show ∀ (Z : X.Opens) (j : Z ≤ V), Z = V ⊓ U →
      Function.Bijective (LocalFrameMap.res (chart U) j) from by
        rintro _ j rfl
        exact onOpen_local (functions X) U V) _ _ eq
  apply (Function.Bijective.of_comp_iff' (onOpen_local (functions X) W V) _).mp
  have eq : (LocalFrameMap.res (chart W) (inf_le_left : V ⊓ W ≤ V)) ∘ (arrow i t).app V =
      (arrow i t).app (V ⊓ W) ∘ LocalFrameMap.res (chart U) inf_le_left := by
    funext x
    exact (naturality (arrow i t) inf_le_left x).symm
  rw [eq]
  exact (arrow_inside i ht inf_le_right).comp b

end TwoCharts
end
end ACSP.Inversion.ProjectivePair.Cech

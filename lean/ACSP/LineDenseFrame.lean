import ACSP.LineDenseRestriction
import ACSP.PointImageEpi

/-! # A map to a direct image is determined on a single frame -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {L : X.Modules} {U V : X.Opens}
set_option maxHeartbeats 1000000

namespace LocalFrameMap

theorem dense_inf (free : locallyFreeOne L) (U V : X.Opens) [Nonempty U] :
    Function.Injective (res L (inf_le_left : V ⊓ U ≤ V)) := by
  by_cases ne : Nonempty V
  · have : Nonempty (V ⊓ U : X.Opens) := by
      exact ⟨⟨genericPoint X,((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
        (by simpa using ne),((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
        (by simpa using (inferInstance : Nonempty U))⟩⟩
    exact dense_res free _
  have hv : V = ⊥ := le_bot_iff.mp fun x h => False.elim (ne ⟨⟨x,h⟩⟩)
  subst V
  exact fun a b _ => (PointImage.bottom L).elim a b

theorem dense_frame (free : locallyFreeOne L) {π : X ⟶ Y} {M : Y.Modules}
    {W : Y.Opens} [Nonempty (π ⁻¹ᵁ W)] {t : Γ(M,W)} (fr : FrameOn M W t)
    (f g : M ⟶ (Scheme.Modules.pushforward π).obj L) (eq : f.app W t = g.app W t) :
    f = g := by
  let P := (Scheme.Modules.pushforward π).obj L
  have inj (V : Y.Opens) : Function.Injective (res P (inf_le_left : V ⊓ W ≤ V)) :=
    dense_inf free (π ⁻¹ᵁ W) (π ⁻¹ᵁ V)
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  apply inj V
  rw [← naturality,← naturality]
  obtain ⟨a,h⟩ := (fr (V ⊓ W) inf_le_right).2 (res M inf_le_left x)
  rw [← h,f.app_smul,g.app_smul,naturality,naturality,eq]

end LocalFrameMap
end
end ACSP.Inversion.ProjectivePair.Cech


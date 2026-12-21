import ACSP.PointImageFrame

/-! # Evaluation is an epimorphism of sheaves -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (rat : z ≫ p = 𝟙 _)

include rat in
theorem unit_epi (free : LocalFrameMap.locallyFreeOne L) :
    Epi (LocalFrameMap.pull z L) := by
  constructor
  intro M r s eq
  apply Scheme.Modules.hom_ext
  intro V
  ext x
  let I := {W : X.Opens // W ≤ V ∧ ∃ e : Γ(L,W), LocalFrameMap.FrameOn L W e}
  have cov : V ≤ ⨆ i : I, i.val := by
    intro y hy
    obtain ⟨W,h,⟨_,e,he⟩,hw⟩ := LocalFrameMap.affine_frame free V y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W,h,e,he⟩,hw⟩
  let F : TopCat.Sheaf Ab X := ⟨M.presheaf,M.isSheaf⟩
  apply F.eq_of_locally_eq' (fun i : I => i.val) V
    (fun i => homOfLE i.property.1) cov
  intro i
  obtain ⟨e,he⟩ := i.property.2
  let j := i.property.1
  change restrict p M j (onSections p r V x) = restrict p M j (onSections p s V x)
  rw [← onSections_restrict,← onSections_restrict]
  obtain ⟨w,hw⟩ := pull_surjective rat he
    (restrict p (directImage L z) j x)
  rw [← hw]
  exact congrArg (fun b : L ⟶ M => b.app i.val w) eq

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech


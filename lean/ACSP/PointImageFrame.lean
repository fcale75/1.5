import ACSP.PointImageScalars

/-! # The fiber of a line bundle and the evaluation map -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {z : Spec (CommRingCat.of k) ⟶ X}
    {L : X.Modules} {U : X.Opens} {N : (Spec (CommRingCat.of k)).Modules}

set_option maxHeartbeats 800000

namespace PointImage

variable (rat : z ≫ p = 𝟙 _)

open LocalFrameMap

theorem pulled_basis {e : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U e) :
    TensorFrame.Generator Γ(Spec (CommRingCat.of k),z ⁻¹ᵁ U)
      (LocalFrameMap.pullSection z L U e) := by
  have h := inverseImage_frame z frame _ le_rfl
  change TensorFrame.Generator _
    (((pullback z).obj L).presheaf.map (𝟙 _) (LocalFrameMap.pullSection z L U e)) at h
  rw [CategoryTheory.Functor.map_id] at h
  exact h

include rat in
theorem pull_surjective {e : Γ(L,U)} (frame : LocalFrameMap.FrameOn L U e) :
    Function.Surjective ((pull z L).app U) := by
  intro y
  by_cases mem : z (IsLocalRing.closedPoint k) ∈ U
  · obtain ⟨a,ha⟩ := (point_basis rat mem _ (pulled_basis frame)).2 y
    exact ⟨a • (show Sections p L U from e),
      (_root_.map_smul (onSections p (pull z L) U) a (show Sections p L U from e)).trans ha⟩
  exact ⟨0,(away (IsLocalRing.closedPoint k) ((pullback z).obj L) U mem).elim _ _⟩

include rat in
theorem has_basis (free : locallyFreeOne L) :
    ∃ x : Sections p ((pushforward z).obj ((pullback z).obj L)) ⊤,
      Function.Bijective (fun a : k => a • x) := by
  obtain ⟨V,hV,e,he⟩ := free (z (IsLocalRing.closedPoint k))
  have fr := inverseImage_frame z he ⊤ (preimage_top hV).symm.le
  exact ⟨_,point_basis rat (U := ⊤) (by trivial) _ fr⟩

def trivialization (rat : z ≫ p = 𝟙 _) (free : locallyFreeOne L) :
    k ≃ₗ[k] Sections p ((pushforward z).obj ((pullback z).obj L)) ⊤ :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (has_basis rat free).choose)
    (has_basis rat free).choose_spec

end PointImage

end
end ACSP.Inversion.ProjectivePair.Cech


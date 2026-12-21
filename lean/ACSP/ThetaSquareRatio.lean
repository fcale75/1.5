import ACSP.ThetaCompatiblePairs
import ACSP.PointImageNormalize

/-! # Correcting a lift by the ratio of two bundle maps -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

open CategoryTheory.Limits (zero_comp comp_zero)
variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X}
    (rat : z ≫ p = 𝟙 _) (free : LocalFrameMap.locallyFreeOne P)
    (i : (pullback f).obj L ≅ P)

include rat free in
theorem along_ne_zero : alongSection i ≠ 0 := by
  intro eq
  have h : scalarMap p P 0 = 𝟙 P := by
    apply along_cancel i
    rw [eq,zero_comp,zero_comp]
  exact zero_ne_one (scalar_faithful rat free h)

include rat free in
theorem correct [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    [IsIso t] [IsIso α] [IsIso β] (e : u ≫ f = f ≫ t) :
    ∃ c : kˣ, LiftSquare f (alongSection i) α (scalarMap p P c.val ≫ β) := by
  have : (pushforward t).IsEquivalence := translation_equivalence t
  have : IsIso (pushLift e β) := by unfold pushLift; infer_instance
  obtain ⟨c,hc⟩ := along_constant rat free i
    ((α ≫ (pushforward t).map (alongSection i)) ≫ inv (pushLift e β))
  have eq : α ≫ (pushforward t).map (alongSection i) =
      alongSection i ≫ pushLift e (scalarMap p P c ≫ β) := by
    rw [pushLift,Functor.map_comp,Category.assoc,← Category.assoc,← hc,
      Category.assoc,← pushLift,IsIso.inv_hom_id,Category.comp_id]
  have nz : c ≠ 0 := by
    intro hz
    rw [hz,PointImage.scalar_zero,zero_comp, pushLift,Functor.map_zero,zero_comp,comp_zero] at eq
    apply along_ne_zero rat free i
    apply (pushforward t).map_injective
    apply (cancel_epi α).mp
    rw [eq,Functor.map_zero,comp_zero]
  exact ⟨Units.mk0 c nz,e,eq⟩

end LiftSquare

end
end ACSP.Inversion.ProjectivePair.Cech


import ACSP.CechTransportFirst
import ACSP.OddInitialBundle

/-! # How an action on the evaluation sequence acts on ordinary classes -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L) (a : X.left ⟶ X.left)
set_option maxHeartbeats 1200000


open Scheme.Modules BundleChain
namespace FixedLift
variable {A a} (T : A.FixedLift a)
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L)
    [CharP k 2] (van : ∀ j, affineAcyclic (bundle L j))
    (ρ : Limit D L van →ₗ[k] Limit D L van)
    (compat : ∀ x, ρ ((A.tower van).project x) =
      (A.tower van).project (T.action free van x))

include compat in
theorem on_classes (j : OddIndex) (z : H D L j) :
    ρ (inc D L van j z) = inc D L van j
      (pullFirstOver T.over D D (van j) (alongSection (T.iso j)) z) := by
  obtain ⟨x,rfl⟩ := ((A.tower van).ev j).surj z
  have h := compat ((A.tower van).insert j x)
  erw [(A.tower van).project_insert,T.action_insert free van j x,(A.tower van).project_insert] at h
  exact h.trans (congrArg (inc D L van j)
    ((T.rigid j).forget T.over (A.acyclic j) (van j) x))

include compat in
theorem on_base (ha : a ≫ a = 𝟙 X.left) (ac : affineAcyclic L) :
    ∃ l : (pullback a).obj L ≅ L,
      chain ha (alongSection l) (alongSection l) = (pushforwardId X.left).inv.app L ∧
      ∀ x : firstCohomology X.hom D L,
        ρ (inc D L van 1 (fromBase D L van 1 x)) =
          inc D L van 1 (fromBase D L van 1 (pullFirstOver T.over D D ac (alongSection l) x)) := by
  obtain ⟨i,hi⟩ := initial_bundle (D := D) L (van 1)
  refine ⟨transportIso i (T.iso 1),transport_twice i _ ha (T.twice free ha 1),?_⟩
  intro x
  rw [T.on_classes free van ρ compat]
  apply congrArg (inc D L van 1)
  unfold fromBase
  rw [hi,hi]
  exact transport_first i (T.iso 1) D T.over ac (van 1) x

end FixedLift
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData

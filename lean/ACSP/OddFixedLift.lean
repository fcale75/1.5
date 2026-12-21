import ACSP.OddSlicePull

/-! # A rigidified pullback preserving each odd level acts on the ideal in the limit -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L) (a : X.left ⟶ X.left)
set_option maxHeartbeats 1200000

structure FixedLift where
  over : a ≫ X.hom = X.hom
  times_eq : ∀ j, a ≫ times X j = times X j ≫ a
  iso : ∀ j, (Scheme.Modules.pullback a).obj (bundle L j) ≅ bundle L j
  rigid : ∀ j, (A.point j).Rigid (A.point j) (alongSection (iso j))

namespace FixedLift
variable {A a} (T : A.FixedLift a) [CharP k 2]
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L) (van : ∀ j, affineAcyclic (bundle L j))

include free in
theorem commute {j l : OddIndex} (h : j ≤ l) (x : A.M j) :
    A.pullIdeal T.over (T.rigid l) (A.move j l h x) =
    A.move j l h (A.pullIdeal T.over (T.rigid j) x) := by
  let ha := Over.w ((𝟙 X)^(ratio h).n)
  have rat := Over.w (1 : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  exact PointSequence.Rigid.pull_square (A.rigid h) (T.rigid l) (T.rigid j) (A.rigid h)
    (T.times_eq (ratio h))
    (PointSequence.Rigid.chain_equal (A.rigid h) (T.rigid l) (T.rigid j) (A.rigid h)
      (T.times_eq (ratio h)) rat (free_bundle L free l) (T.iso j)
      (transitionIso L (step_eq h)) rfl rfl)
    ha T.over T.over ha (A.acyclic l) (A.acyclic j) (A.acyclic l) x

def action : (A.tower van).Total →ₗ[k] (A.tower van).Total :=
  Module.DirectLimit.lift k OddIndex (A.tower van).middle (A.tower van).changeLevel
    (fun j => ((A.tower van).insert j).comp (A.pullIdeal T.over (T.rigid j))) (by
      intro j l h x
      refine (congrArg ((A.tower van).insert l) (T.commute free h x)).trans ?_
      exact (A.tower van).insert_change h _)

theorem action_insert (j : OddIndex) (x : A.M j) :
    T.action free van ((A.tower van).insert j x) =
      (A.tower van).insert j (A.pullIdeal T.over (T.rigid j) x) := by
  unfold action PointedTower.insert
  erw [Module.DirectLimit.lift_of]
  rfl

end FixedLift
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData

import ACSP.CechSquareComparison
import ACSP.OddFixedLift
import ACSP.OddInitialCohomology

/-! # Inclusion of the initial evaluation sequence in the odd tower -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] [CharP k 2]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o} (A : OriginData D L)
    [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    (free : locallyFreeOne L) (ac : ∀ j, affineAcyclic (bundle L j))
set_option maxHeartbeats 1600000
namespace OriginData
variable (T : A.FixedLift s)
local notation "U" => OriginData.tower ac A

variable {V : Cover k} {Q : V.Square}
    (H : Pull Q.seq (A.point 1).extension V.onIdeal (A.pullIdeal T.over (T.rigid 1)))

def initialPull :
    Pull Q.seq (U).evaluation V.onIdeal (T.action free ac) where
  middle := ((U).insert 1).comp H.middle
  classes := (inc D L ac 1).comp H.classes
  base c := congrArg ((U).insert 1) (H.base c)
  comm x := (congrArg ((U).insert 1) (H.comm x)).trans
    (T.action_insert free ac 1 (H.middle x)).symm
  over x := ((U).project_insert 1 (H.middle x)).trans (congrArg (inc D L ac 1) (H.over x))

def initialBase : V.H →ₗ[k] firstCohomology X.hom D L :=
  (LinearEquiv.ofBijective _ (fromBase_bijective D L ac)).symm.toLinearMap.comp H.classes

theorem initial_class (x : V.H) :
    inc D L ac 1 (fromBase D L ac 1 (A.initialBase ac T H x)) =
      (A.initialPull free ac T H).classes x :=
  congrArg (inc D L ac 1)
    ((LinearEquiv.ofBijective _ (fromBase_bijective D L ac)).apply_symm_apply (H.classes x))

end OriginData
end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology


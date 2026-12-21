import ACSP.HamiltonFinitePull

/-! # The action on the inverse images of the odd levels -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField
noncomputable section
open scoped Classical


variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} (D : Atlas X.left s o)
    {L : X.left.Modules} (van : ∀ j : OddIndex, affineAcyclic (OddCohomology.bundle L j))
    [IsCommMonObj X] [IsProper X.hom] [ConnectedSpace X.left] [IsAlgClosed k]
    (et : LocalFrameMap.oddEtale X) (free : LocalFrameMap.locallyFreeOne L)
    (B : Lifts L) (P : B.Graphs)

set_option maxHeartbeats 1000000

variable (labels : ThetaLabels B P X₀)

variable (U : PointedTower D L van) {u : AddMonoid.End X₀} {a : OddIndex}

namespace FinitePull
variable {D van B P labels U} (R : FinitePull labels U u a)

def middle (j : OddIndex) : U.part j →ₗ[k] U.part (a*j) :=
  (U.atLevel et free (a*j)).toLinearMap.comp
    ((R.onIdeal j).comp (U.atLevel et free j).symm.toLinearMap)

theorem middle_apply (j : OddIndex) (x : U.middle j) :
    R.middle et free j (U.atLevel et free j x) =
      U.atLevel et free (a*j) (R.onIdeal j x) := by
  simp only [middle,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

theorem middle_point (j : OddIndex) (c : k) (z : U.part j)
    (hz : z.val = U.evaluation.ι c) :
    (R.middle et free j z).val = U.evaluation.ι c := by
  have e : z = U.atLevel et free j ((U.ev j).ι c) :=
    Subtype.ext (hz.trans (U.atLevel_point et free j c).symm)
  rw [e,R.middle_apply,R.rigid,U.atLevel_point]

def integral : IntegralPullback (q.cechLevels D van et free B P labels) U.evaluation u a where
  middle := R.middle et free
  classes := R.classes et free
  rigid j c := R.middle_point et free j c _ rfl
  graph := R.graph
  lifts := R.lifts
  compatible := R.classes_action et free
  over := by
    intro j y
    obtain ⟨x,rfl⟩ := (U.atLevel et free j).surjective y
    have eq : (q.cechLevels D van et free B P labels).forget U.evaluation j
        (U.atLevel et free j x) = identify D L van et free j ((U.ev j).π x) :=
      Subtype.ext (U.atLevel_over et free j x)
    erw [eq,R.middle_apply et free j x,R.classes_apply et free j ((U.ev j).π x)]
    apply Subtype.ext
    exact (U.atLevel_over et free (a*j) (R.onIdeal j x)).trans
      (congrArg (fun z => (identify D L van et free (a*j) z).val) (R.over j x))

theorem integral_apply (j : OddIndex) (x : U.middle j) :
    ((R.integral q et free).middle j (U.atLevel et free j x)).val =
      U.insert (a*j) (R.onIdeal j x) :=
  congrArg Subtype.val (R.middle_apply et free j x)

end FinitePull

end
end ACSP.Arithmetic.HamiltonSplit


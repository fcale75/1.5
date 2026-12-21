import ACSP.OddEvaluationSheaf

/-! # At level one the affine vanishing input applies to the original sheaf -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace MonObj
noncomputable section
set_option maxHeartbeats 800000
variable {X : Scheme.{0}} {L M : X.Modules}

theorem affine_of_iso (e : L ≅ M) (ac : affineAcyclic L) : affineAcyclic M := by
  let := HasExt.standard (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
  intro U aff n
  let F := Sheaf.cohomologyPresheafFunctor.{1} (Opens.grothendieckTopology X) (n+1)
  let i := (F.mapIso ((additiveSheaf X).mapIso e)).app (Opposite.op U)
  let := ac U aff n
  exact Function.Injective.subsingleton (ConcreteCategory.bijective_of_isIso i.inv).1

namespace OddCohomology
variable {k : Type} [Field k] {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z]
    {N : Z.left.Modules}

theorem affine_initial (ac : ∀ j, affineAcyclic (bundle N j)) : affineAcyclic N := by
  have h := ac 1
  unfold bundle times at h
  rw [OddIndex.n_one,pow_one] at h
  exact affine_of_iso ((Scheme.Modules.pullbackId Z.left).app N) h

end OddCohomology
end
end ACSP.Inversion.ProjectivePair.Cech

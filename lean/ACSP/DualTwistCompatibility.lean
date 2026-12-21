import ACSP.DualTwistFormula
import ACSP.DualEvaluationFaithful

/-! # The pullback of a polarization on the explicit dual -/
namespace ACSP.Arithmetic.HamiltonSplit.Picard
open Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
variable {I J X X₁ H P : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup X] [AddCommGroup X₁] [AddCommGroup H] [AddCommGroup P]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {mat : H →+ Matrix (I × J) (I × J) Rational}
    (C : Picard O P mat) (ev : H →+ (X →+ X₁))
    (u : O) (g : X →+ X) (t : X₁ →+ X₁) (h : H →+ H)

theorem picard_pull_point
    (adj : ∀ r, mat (h r) = u.valᴴ * mat r * u.val)
    (formula : ∀ r x, ev (h r) x = t (ev r (g x))) (a : P) (x : X) :
    ev (C.hom (C.pull u a)) x = t (ev (C.hom a) (g x)) := by
  have eq : C.hom (C.pull u a) = h (C.hom a) :=
    C.faithful ((C.adjoint u a).trans (adj _).symm)
  rw [eq,formula]

end
end ACSP.Arithmetic.HamiltonSplit.Picard

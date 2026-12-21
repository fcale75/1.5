import ACSP.DualAdjoint

/-! # The map from the dual quotient back to the product of curves -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

/-- On points this is dual to the original quotient map. -/
def dualForward : q.Dual →+ (J → Points k) :=
  QuotientAddGroup.lift _ (q.isogeny.degree • AddMonoidHom.id (J → Points k))
    (fun z h => show q.isogeny.degree • z = 0 from q.dual_killed h)

theorem dualForward_map (z : J → Points k) :
    q.dualForward (q.dualMap z) = q.isogeny.degree • z := rfl

theorem map_dualForward (y : q.Dual) :
    q.dualMap (q.dualForward y) = q.isogeny.degree • y := by
  obtain ⟨z,rfl⟩ := q.dual_onto y
  rw [q.dualForward_map,map_nsmul]

theorem dualForward_onto : Function.Surjective q.dualForward := by
  intro z
  choose x hx using fun j => divide_odd q.isogeny.odd (z j)
  exact ⟨q.dualMap x,funext hx⟩

def pullToPower (f : X →+ q.Dual) : AddMonoid.End (J → Points k) :=
  q.dualForward.comp (f.comp q.φ)

theorem pullToPower_injective : Function.Injective q.pullToPower := by
  intro f g h
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,hz⟩ := q.onto_odd _ q.isogeny.odd x
  rw [← hz,AddMonoidHom.nsmul_apply,map_nsmul,map_nsmul,← q.map_dualForward,
      ← q.map_dualForward]
  exact congrArg q.dualMap (DFunLike.congr_fun h z)

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

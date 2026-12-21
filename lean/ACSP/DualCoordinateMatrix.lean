import ACSP.DualPointGroup

/-! # The dual coordinate maps and their rational matrices -/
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

variable [DecidableEq J] (w : Omega k)
local notation "Mat" => Matrix J J Rational
local notation "ι" => integerMatrix J
local notation "ρ" => Omega.powerAction w J

theorem integer_single (s r : J) :
    ι (single s r 1) = (single s r 1 : Mat) := by
  apply Matrix.ext
  intro i j
  change integerQuaternion (single s r 1 i j) = _
  simp [Matrix.single_apply]

omit [IsAlgClosed k] in
theorem power_single (s r : J) (P : J → Points k) :
    ρ (single s r 1) P = Pi.single s (P r) := by
  funext i
  change (∑ j, w.integral (single s r 1 i j) (P j)) = _
  rw [Finset.sum_eq_single r]
  · by_cases e : i = s
    · subst i
      simp
    simp [Ne.symm e,e]
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

def entryMap (r s : J) : X →+ q.Dual :=
  (q.dualCoordinate s).comp ((Pi.evalAddMonoidHom _ r).comp q.isogeny.toPower)

theorem entry_upstairs (r s : J) (P : J → Points k) :
    q.dualMap (ρ (q.isogeny.degree • single s r 1) P) = q.entryMap r s (q.φ P) := by
  change _ = q.dualCoordinate s (q.isogeny.toPower (q.φ P) r)
  rw [q.return_forward,map_nsmul,Pi.smul_apply,map_nsmul]
  change q.dualMap (q.isogeny.degree • ρ (single s r 1) P) = _
  rw [power_single,map_nsmul]
  rfl

def entryHom (r s : J) : q.HomDual w :=
  ⟨(q.isogeny.degree • (single s r 1 : Mat),q.entryMap r s),
    1,odd_one,q.isogeny.degree • single s r 1,by rw [map_nsmul,integer_single,one_smul],
    fun P => (q.entry_upstairs w r s P).trans (one_smul _ _).symm⟩

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

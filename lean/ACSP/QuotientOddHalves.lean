import ACSP.DualEvaluationFaithful

/-! # Halving on the geometric points of the quotient -/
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
variable [Fintype J]


variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

include q in
theorem killed_by_odd (x : X) : ∃ n : ℕ, Odd n ∧ n • x = 0 := by
  obtain ⟨P,rfl⟩ := q.onto x
  obtain ⟨n,o,h⟩ := power_odd P
  exact ⟨n,o,by rw [← map_nsmul,h,map_zero]⟩

def doublePoint : X ≃+ X :=
  let d : X →+ X := AddMonoidHom.id X + AddMonoidHom.id X
  AddEquiv.ofBijective d (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨_,⟨r,rfl⟩,eq⟩ := q.killed_by_odd x
      change x+x = 0 at hx
      rw [add_smul,one_smul,mul_comm,mul_smul,two_smul,hx,smul_zero,zero_add] at eq
      exact eq
    intro x
    obtain ⟨_,⟨r,rfl⟩,eq⟩ := q.killed_by_odd x
    rw [add_smul,one_smul,mul_smul,two_smul] at eq
    exact ⟨-(r • x),show -(r • x) + -(r • x) = x by
      rw [← neg_add,eq_neg_of_add_eq_zero_left eq,neg_neg]⟩)

def halfPoint : X →+ X := q.doublePoint.symm.toAddMonoidHom

theorem halfPoint_add (x : X) : q.halfPoint x + q.halfPoint x = x :=
  q.doublePoint.apply_symm_apply x

theorem halfPoint_map (u : X →+ X) (x : X) : q.halfPoint (u x) = u (q.halfPoint x) := by
  apply q.doublePoint.injective
  change q.halfPoint (u x) + q.halfPoint (u x) = u (q.halfPoint x) + u (q.halfPoint x)
  rw [halfPoint_add,← map_add,halfPoint_add]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

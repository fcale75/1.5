import ACSP.DualQuotientForward

/-! # Descending a symmetric matrix after doubling -/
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
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

theorem symmetric_lift (f : X →+ q.Dual) (a : Matrix J J ℍ[ℤ]) (sym : star a = a)
    (ev : ∀ z, w.powerAction J a z = q.pullToPower f z + q.pullToPower f z) :
    ∃ h : q.HomDual w, q.adjoint w h = h ∧ (q.dualMaps w).ev h = f + f := by
  let n := q.isogeny.degree
  let m := (n:ℚ)⁻¹ • integerMatrix J a
  have lift : integerMatrix J a = n • m := by
    have hn : (n:ℚ) ≠ 0 := by exact_mod_cast q.isogeny.odd.pos.ne'
    rw [← Nat.cast_smul_eq_nsmul ℚ n,smul_inv_smul₀ hn]
  have mem : (m,f + f) ∈ q.HomDual w := by
    refine ⟨n,q.isogeny.odd,a,lift,fun z => ?_⟩
    change q.dualMap (w.powerAction J a z) = n • (f (q.φ z) + f (q.φ z))
    rw [ev]
    exact (congrArg q.dualMap (map_add q.dualForward (f (q.φ z)) (f (q.φ z))).symm).trans
      (q.map_dualForward _)
  let h : q.HomDual w := ⟨(m,f + f),mem⟩
  refine ⟨h,?_,rfl⟩
  apply q.dual_faithful w
  rw [q.adjoint_matrix]
  change mᴴ = m
  unfold m
  rw [conjTranspose_smul,star_trivial,← integer_adjoint,sym]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

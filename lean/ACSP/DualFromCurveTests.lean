import ACSP.DualQuotientSymmetric
import ACSP.CurveOppositeMatrices
import ACSP.QuotientOddHalves

/-! # Determination of a transpose by the four curve tests -/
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

theorem scaled_lift (f : X →+ q.Dual) (a : Matrix J J ℍ[ℤ])
    (ev : ∀ z, w.powerAction J a z = q.pullToPower f z + q.pullToPower f z) :
    ∃ h : q.HomDual w, (q.dualMaps w).matrix h = (q.isogeny.degree:ℚ)⁻¹ • integerMatrix J a ∧ (q.dualMaps w).ev h = f + f := by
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
  exact ⟨h,rfl,rfl⟩

set_option maxHeartbeats 2500000 in
theorem dual_of_traces (h : q.HomDual w) (g : X →+ q.Dual)
    (tests : w.oppositeTraces (q.pullToPower ((q.dualMaps w).ev h)) (q.pullToPower g)) :
    g = (q.dualMaps w).ev (q.adjoint w h) := by
  obtain ⟨a,u,v⟩ := w.opposite_matrices _ _ tests
  obtain ⟨r,hr,er⟩ := q.scaled_lift w _ a u
  obtain ⟨s,hs,es⟩ := q.scaled_lift w _ (star a) v
  have rel : s = q.adjoint w r := by
    apply q.dual_faithful w
    rw [q.adjoint_matrix,hr,hs,integer_adjoint,conjTranspose_smul,star_trivial]
  have val : r = h+h := q.dual_evaluation w (er.trans (map_add (q.dualMaps w).ev h h).symm)
  rw [rel,val,map_add,map_add] at es
  apply AddMonoidHom.ext
  intro x
  have eq := DFunLike.congr_fun es.symm (q.halfPoint x)
  rw [AddMonoidHom.add_apply,AddMonoidHom.add_apply,← map_add g,
    ← map_add ((q.dualMaps w).ev (q.adjoint w h)),q.halfPoint_add] at eq
  exact eq

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

import ACSP.CurveRationalEntry
import ACSP.TraceFactorColumns

/-! # Pulling a rational homomorphism back to the original power

The quotient and its dual contribute the factor N². Clearing the extra
factor of 2 treats the enlarged group of homomorphisms as well. -/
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


set_option maxHeartbeats 3200000
open Index

theorem pull_entry (f : X →+ q.Dual) (M : Matrix J J Rational)
    (h : q.HomDual w) (mat : (q.dualMaps w).matrix h = M + M)
    (ev : ∀ x, (q.dualMaps w).ev h x = f (x+x)) (s t : J) :
    curveEntry w (fun x => q.pullToPower f (Pi.single t x) s)
      (q.isogeny.degree • M s t) := by
  obtain ⟨n,odd,a,ha,act⟩ := Between.spec h
  change integerMatrix J a = n • (q.dualMaps w).matrix h at ha
  rw [mat] at ha
  let d := q.isogeny.degree
  refine ⟨n * 2,mul_ne_zero odd.pos.ne' (by decide),d • a s t,?_,?_⟩
  · have e : integerQuaternion (a s t) = n • (M s t + M s t) :=
      congrArg (fun U : Matrix J J Rational => U s t) ha
    rw [map_nsmul,e,smul_comm (n*2) d,mul_smul,two_smul]
  intro x
  let z : J → Points k := Pi.single t x
  have e := congrArg q.dualForward (act z)
  change q.dualForward (q.dualMap (w.powerAction J a z)) =
    q.dualForward (n • (q.dualMaps w).ev h (q.φ z)) at e
  rw [q.dualForward_map,ev,← map_add,← map_nsmul f,← map_nsmul q.φ] at e
  have single : (Pi.single t ((n * 2) • x) : J → Points k) = n • (z+z) := by
    funext j
    by_cases eq : j = t
    · subst j
      simp [z,mul_smul,two_smul]
    simp [z,eq]
  dsimp only
  rw [single,map_nsmul w.integral]
  change d • w.integral (a s t) x = _
  rw [← matrix_at w a s t x]
  exact congrFun e s

theorem pull_half_entry (S : AddSubgroup (q.HomDual w))
    (half : X →+ X) (twice : ∀ h, h + h ∈ S) (law : ∀ x, half x + half x = x)
    (r : S) (s t : J) :
    let D := (q.dualMaps w).halves S half twice law
    curveEntry w (fun x => q.pullToPower (D.ev r) (Pi.single t x) s)
      (q.isogeny.degree • D.matrix r s t) := by
  intro D
  apply q.pull_entry w (D.ev r) (D.matrix r) r.val
  · change _ = (2 : ℚ)⁻¹ • (q.dualMaps w).matrix r.val +
      (2 : ℚ)⁻¹ • (q.dualMaps w).matrix r.val
    rw [← two_smul ℚ,smul_inv_smul₀ (by norm_num : (2 : ℚ) ≠ 0)]
  exact fun x => ((q.dualMaps w).eval_double S half law r x).symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

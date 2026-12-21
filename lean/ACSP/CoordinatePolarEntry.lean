import ACSP.CoordinatePolarMatrix
import ACSP.DualCoordinateMatrix

/-! # The homomorphism for a projected degree-one bundle -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Topology NumberField IsDedekindDomain Filter Inversion
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)
set_option maxHeartbeats 1800000


open Index Matrix Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
variable [IsAlgClosed k] [Fintype J] [DecidableEq J]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (w : Omega k)

theorem entry_of_pull {J' : Type} [DecidableEq J'] (e : J' ≃ J)
    (i : J') (f : q.HomDual w)
    (eq : let g := factorColumns e B.index
          gᴴ * (q.dualMaps w).matrix f * g = q.isogeny.degree^2 • single i i 1) :
    f = q.entryHom w (e i) (e i) := by
  apply q.dual_faithful w
  exact recover_coordinate e B.index B.bounds.choose_spec.odd.pos.ne' _ i eq

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] [Fintype J] [DecidableEq J] in
theorem return_coordinate_onto (i : J) (x : Points k) :
    ∃ z : X, q.isogeny.toPower z i = x := by
  obtain ⟨y,h⟩ := HamiltonCurve.divide_odd q.isogeny.odd x
  refine ⟨q.φ (fun _ => y),?_⟩
  rw [q.return_forward,Pi.smul_apply]
  exact h

variable {H P J' : Type} [AddCommGroup H] [AddCommGroup P] [DecidableEq J']
    (e : J' ≃ J)
    (hom : H →+ q.HomDual w) (pull : H →+ P)
    (polar : P →+ Matrix J' J' Rational)
    (natural : ∀ b, let g := factorColumns e B.index
      polar (pull b) = gᴴ * (q.dualMaps w).matrix (hom b) * g)

include natural in
theorem entry_of_projection (i : J) {b : H} {l : P}
    (up : pull b = q.isogeny.degree^2 • l)
    (pr : polar l = single (e.symm i) (e.symm i) 1) :
    hom b = q.entryHom w i i := by
  have eq := natural b
  dsimp only at eq
  rw [up,map_nsmul,pr] at eq
  simpa only [e.apply_symm_apply] using q.entry_of_pull w e (e.symm i) (hom b) eq.symm

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

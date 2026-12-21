import ACSP.HamiltonPicardAction
import ACSP.RightQuaternionCoordinates

/-! # Theorem A for a right Hermitian space over a Hamilton algebra

Any algebra isomorphism with the Hamilton algebra respects the given
conjugation. The prescribed diagonal works for all the geometric data. -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

open QuadraticForms Hermitian.QuaternionModel.Hamilton Inversion.Integrality
open scoped Classical
variable {F D W : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [CharZero Dᵐᵒᵖ]
    [AddCommGroup W] [Module Dᵐᵒᵖ W] [FiniteDimensional Dᵐᵒᵖ W]
    {σ : F →+* ℝ} {a : Fˣ} {m : ℕ}
    (H : RightForm D W) (sig : H.signature σ)
    (fix : ScalarFixed F D) (e : D ≃ₐ[F] ℍ[F,(-1:F),(-1:F)])
    {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {J : Type} [Fintype J] [DecidableEq J] (b : Basis J ℚ F)
    (w : HamiltonCurve.Omega k) (basis : OddPlace.IntegerBasis b)
local notation "B" => QuaternionModel.opposite (ScalarFixed.model fix e)
local notation "ha" => (rfl : QuaternionModel.a (B) = -1)
local notation "hb" => (rfl : QuaternionModel.b (B) = -1)
local notation "T" => HamiltonCurve.DivisionBasis.all_primes w
local notation "bound" => HamiltonCurve.torsion_bound k
attribute [local instance] finite_matrix_torsionFree
set_option maxHeartbeats 6200000

include sig in
theorem hamilton_right_form (dim : 3 + m = finrank Dᵐᵒᵖ W) (sign : singleNegative σ a) :
    ∃ (v : W) (s : Signature H.left σ v a.val),
      ∀ (i : Fin 3 ⊕ Fin m) {X P : Type} [AddCommGroup X] [AddCommGroup P]
        (q : TateQuotient ((PrimeTate.transport ha hb T basis bound).power (s.diagonal m)) X)
        (classes : Picard (q.integralRing w) P (TateQuotient.dualMaps q w).matrix),
      picardActionCase (i := i) s dim ha hb b w basis q (TateQuotient.dualMaps q w) classes
        (PrimeTate.pointDuality (s.diagonal m) b ha hb T basis bound q)
        (PrimeTate.pullTwist (s.diagonal m) b ha hb T basis bound q) := by
  obtain ⟨x,c,h⟩ := (H.signature_left σ).mp sig
  obtain ⟨v,s⟩ := RealIsometries.prescribe_value (hamilton_positive_norm ha hb σ) h sign
  refine ⟨v,s,?_⟩
  intro i X P _ _ q classes
  exact hamilton_picard_action (i := i) s dim ha hb b w basis q classes

end HamiltonSplit
end
end ACSP.Arithmetic

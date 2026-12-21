import ACSP.HamiltonPrimeLevels
import ACSP.DualTraceIso

/-! # Theorem A with the explicit dual on geometric points

The Picard and theta hypotheses refer to the point groups constructed
from the given quotient. The trace map, its coordinates and the tests
on the dual are no longer parameters.
-/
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

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} [FiniteDimensional k R]

variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

local notation "dual" => TateQuotient.dualMaps q w
local notation "curve" => PrimeTate.pointDuality (w := w) (X := X₀) (k := k) (I := Fin 3 ⊕ Fin m) (B := B) (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q
variable {P₀ : Type} [AddCommGroup P₀]

-- Infer the long remaining proposition from hamilton_prime_levels so the
-- two statements cannot get out of sync when the geometry is refined.
set_option linter.defProp false in
set_option maxHeartbeats 350000 in
/-- Specialize Theorem A to the dual and the pullback formula already constructed.
Its remaining arguments are the geometric arguments of hamilton_prime_levels. -/
def hamilton_point_dual [IsTotallyReal F] :=
  let result : PrimeTate.CurvePullback (sig.diagonal m) b ha hb (HamiltonCurve.DivisionBasis.all_primes w)
      basis (HamiltonCurve.torsion_bound k) (dual) q := (curve)
  let step := hamilton_prime_levels (Y₀ := Y₀) (T₁ := T₁) (E := E) (i := i) (Y := Y) (J := J)
    (P₀ := P₀) (X₁ := q.Dual) (H₀ := q.HomDual w)
    sig dim ha hb b w basis q (dual)
  fun pic => step pic result

end
end HamiltonSplit
end
end ACSP.Arithmetic

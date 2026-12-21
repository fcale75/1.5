import ACSP.DualPrecompose
import ACSP.PoincareImage
import ACSP.DualTraceIso

/-! # Poincaré classes and twists on the explicit point groups -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F J : Type} [Field F] [NumberField F] [Fintype J] [DecidableEq J]

open Matrix HamiltonCurve CurvePlane SplitUnitary
open scoped Quaternion
variable {k : Type} [Field k] [CharP k 2] {w : Omega k}
    {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]
    {B : QuaternionModel F D}
    {ha : B.a = -1} {hb : B.b = -1}

open Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ)
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]


variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)

local notation "A" => TateQuotient.dualMaps q w
local notation "z" => pointIntegral d b ha hb T basis bound q


local notation "τ" => traceIso d b ha hb T basis bound q
local notation "t" => TateQuotient.adjoint q w
local notation "P₀" => PoincareImage.Classes (t) q.Dual

theorem trace_symmetric : (t) (z).f = (z).f := by
  apply q.dual_faithful w
  rw [TateQuotient.adjoint_matrix,(z).matrix,conjTranspose_nsmul,Picard.self_adjoint]

/-- On the dual transport the transpose of the composite with the trace map
through the trace isomorphism on points. -/
def pullTwist (u : q.integralRing w) : q.Dual →+ q.Dual :=
  ((A).ev ((t) (q.precompose w u (z).f))).comp (τ).symm.toAddMonoidHom

theorem pullTwist_trace (u : q.integralRing w) (x : X) :
    pullTwist d b ha hb T basis bound q u ((τ) x) =
      (A).ev ((t) (q.precompose w u (z).f)) x := by
  change (A).ev _ ((τ).symm ((τ) x)) = _
  rw [AddEquiv.symm_apply_apply]

def pointPicard : Picard (q.integralRing w) (P₀) (A).matrix :=
  PoincareImage.picard (t) (q.dual_faithful w) (q.adjoint_matrix w)
    (q.pullHom w) (q.pullHom_adjoint w) (q.pullHom_matrix w)
    (pullTwist d b ha hb T basis bound q)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

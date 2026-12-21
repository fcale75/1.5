import ACSP.DualTwist
import ACSP.DualPointPicard

/-! # Pullback on twists and pullback of the associated homomorphism -/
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


local notation "uT" => pullTwist d b ha hb T basis bound q
variable (u : q.integralRing w)

theorem pullTwist_formula (g : q.HomDual w) (x : X) :
    (uT) u ((A).ev g x) = (A).ev (q.postcompose w u g) x := by
  refine q.twist_all w u ((uT) u) (z).f
    (trace_bijective d b ha hb T basis bound q).2 ?_ g x
  intro y
  rw [TateQuotient.postcompose,trace_symmetric]
  exact pullTwist_trace d b ha hb T basis bound q u y

theorem pullTwist_unique (v : q.Dual →+ q.Dual)
    (g : q.HomDual w) (onto : Function.Surjective ((A).ev g))
    (h : ∀ x, v ((A).ev g x) = (A).ev (q.postcompose w u g) x) :
    v = (uT) u := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := onto y
  rw [h,pullTwist_formula]

theorem pullHom_formula (g : q.HomDual w) (x : X) :
    (A).ev (q.pullHom w u g) x = (uT) u ((A).ev g (q.action w u x)) := by
  have e : q.pullHom w u g = q.postcompose w u (q.precompose w u g) := by
    apply q.dual_faithful w
    rw [TateQuotient.pullHom_matrix,TateQuotient.postcompose_matrix,
      TateQuotient.precompose_matrix,mul_assoc]
  rw [e,← pullTwist_formula,TateQuotient.precompose_point]

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

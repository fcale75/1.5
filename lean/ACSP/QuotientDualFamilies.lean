import ACSP.PicardFromTranspose

/-! # Recovering pullback on the dual from one trace isomorphism -/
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

open AlgebraicGeometry CategoryTheory ProjectivePair.Cech
open scoped CategoryTheory.MonObj
variable {Z₀ : Over (Spec (CommRingCat.of k))} [GrpObj Z₀] [IsProper Z₀.hom]
    [AlgebraicGeometry.IsIntegral Z₀.left]
    {P : Type} [AddCommGroup P] {system : PicardSystem Z₀.left P}
    {v : Multiplicative X ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z₀)}
    {embed : q.Dual →+ P} {products : PicardProducts Z₀}
    (families : DualFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
    (g : q.integralRing w → (Z₀ ⟶ Z₀))
    (act : ∀ u x, v (.ofAdd x) ≫ g u = v (.ofAdd (q.action w u x)))
set_option maxHeartbeats 4100000

include act families in
theorem pull_on_dual (u : q.integralRing w) (y : q.Dual) :
    system.pullClass system (g u).left (embed y) = embed ((uT) u y) := by
  have sym := trace_symmetric d b ha hb T basis bound q
  apply families.action (g u) (q.action w u) (act u) (z).f
    (q.precompose w u (z).f) (q.precompose_point w u (z).f) _ ((uT) u) _ y
  · rw [sym]
    exact (trace_bijective d b ha hb T basis bound q).2
  intro x
  rw [sym]
  exact pullTwist_trace d b ha hb T basis bound q u x

def familyPicard : Picard (q.integralRing w) P (A).matrix :=
  families.picard (q.dual_evaluation w) (q.dual_faithful w) (q.adjoint_matrix w)
    g (q.action w) act (uT) (q.pullHom w)
    (pull_on_dual d b ha hb T basis bound q families g act)
    (pullHom_formula d b ha hb T basis bound q) (q.pullHom_matrix w)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

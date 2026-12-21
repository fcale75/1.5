import ACSP.QuotientHalfDuality

/-! # Pullback on the quotient and on the enlarged group of homomorphisms -/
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
    (families : DoubledFamilies v (q.dualMaps w).ev (q.adjoint w) embed system products)
    (g : q.integralRing w → (Z₀ ⟶ Z₀))
    (act : ∀ u x, v (.ofAdd x) ≫ g u = v (.ofAdd (q.action w u x)))
set_option maxHeartbeats 8000000

local notation "N" => HalfFamilies.numerators v (DualMaps.ev (A)) (t) embed system products
local notation "tw" => DoubledFamilies.twice families
local notation "A₂" => DualMaps.halves (A) (N) (TateQuotient.halfPoint q) (tw) (TateQuotient.halfPoint_add q)
local notation "fam" => DoubledFamilies.complete (TateQuotient.halfPoint q) families (TateQuotient.halfPoint_add q) (TateQuotient.adjoint_twice q w)
local notation "lift₂" => DualMaps.lift (N) (tw)
local notation "t₂" => HalfFamilies.adjoint (v := v) (P := system) (S := products)
    (embed := embed) (ev := (DualMaps.ev (A))) (TateQuotient.adjoint_twice q w)

include act families in
theorem half_action (u : q.integralRing w) (y : q.Dual) :
    system.pullClass system (g u).left (embed y) = embed ((uT) u y) := by
  have sym := trace_symmetric d b ha hb T basis bound q
  have eq (f : q.HomDual w) : (A₂).ev ((lift₂) f) = (A).ev f :=
    AddMonoidHom.ext ((A).lift_eval (N) (tw) q.halfPoint q.halfPoint_add f)
  have adj (f : q.HomDual w) : (A₂).ev ((t₂) ((lift₂) f)) = (A).ev ((t) f) := by
    rw [lift_adjoint d b ha hb T basis bound q families,eq]
  refine (fam).action (g u) (q.action w u) (act u) ((lift₂) (z).f)
    ((lift₂) (q.precompose w u (z).f)) ?_ ?_ ((uT) u) ?_ y
  · intro x
    change (A₂).ev ((lift₂) (q.precompose w u (z).f)) x =
      (A₂).ev ((lift₂) (z).f) (q.action w u x)
    rw [eq,eq,TateQuotient.precompose_point]
  · change Function.Surjective ((A₂).ev ((t₂) ((lift₂) (z).f)))
    rw [adj,sym]
    exact (trace_bijective d b ha hb T basis bound q).2
  intro x
  change (uT) u ((A₂).ev ((t₂) ((lift₂) (z).f)) x) =
    (A₂).ev ((t₂) ((lift₂) (q.precompose w u (z).f))) x
  rw [adj,sym,adj]
  exact pullTwist_trace d b ha hb T basis bound q u x

def halfPull (u : q.integralRing w) : (N) →+ (N) :=
  ((q.pullHom w u).comp (N).subtype).codRestrict (N) (fun f =>
    HalfFamilies.pull_mem (g u) (q.action w u) ((uT) u) (q.pullHom w u) (act u)
      (half_action d b ha hb T basis bound q families g act u)
      (pullHom_formula d b ha hb T basis bound q u) (q.pullHom_adjoint w u) f.property)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

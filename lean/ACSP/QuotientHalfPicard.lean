import ACSP.QuotientHalfAction

/-! # Picard operations for the enlarged lattice -/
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

local notation "m₂" => halfPull d b ha hb T basis bound q families g act

theorem halfPull_formula (u : q.integralRing w) (f : N) (x : X) :
    (A₂).ev ((m₂) u f) x = (uT) u ((A₂).ev f (q.action w u x)) := by
  change (A).ev (q.pullHom w u f.val) (q.halfPoint x) =
    (uT) u ((A).ev f.val (q.halfPoint (q.action w u x)))
  rw [pullHom_formula d b ha hb T basis bound q]
  exact congrArg (fun y => (uT) u ((A).ev f.val y)) (q.halfPoint_map (q.action w u) x).symm

theorem halfPull_matrix (u : q.integralRing w) (f : N) :
    (A₂).matrix ((m₂) u f) = u.valᴴ * (A₂).matrix f * u.val := by
  change (2:ℚ)⁻¹ • (A).matrix (q.pullHom w u f.val) =
    u.valᴴ * ((2:ℚ)⁻¹ • (A).matrix f.val) * u.val
  rw [TateQuotient.pullHom_matrix,Matrix.mul_smul,Matrix.smul_mul]

def halfPicard : Picard (q.integralRing w) P (A₂).matrix :=
  (fam).picard (half_evaluation d b ha hb T basis bound q families)
    ((A).halves_faithful (N) (tw) q.halfPoint q.halfPoint_add (q.dual_faithful w))
    (half_adjoint d b ha hb T basis bound q families) g (q.action w) act (uT) (m₂)
    (half_action d b ha hb T basis bound q families g act)
    (halfPull_formula d b ha hb T basis bound q families g act)
    (halfPull_matrix d b ha hb T basis bound q families g act)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

import ACSP.PicardDoubledFamilies
import ACSP.PicardHalfPull
import ACSP.QuotientOddHalves

/-! # The original curve homomorphisms and the transpose after enlargement -/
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
variable {Z₀ : Over (Spec (CommRingCat.of k))} [GrpObj Z₀]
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

def halfDuality : CurvePullback d b ha hb T basis bound (A₂) q where
  pairing := (pointDuality d b ha hb T basis bound q).pairing
  pull := (pointDuality d b ha hb T basis bound q).pull
  hom i j := (lift₂) ((pointDuality d b ha hb T basis bound q).hom i j)
  matrix i j := ((A).lift_matrix (N) (tw) q.halfPoint q.halfPoint_add _).trans
    ((pointDuality d b ha hb T basis bound q).matrix i j)
  evaluate i j x := ((A).lift_eval (N) (tw) q.halfPoint q.halfPoint_add _ x).trans
    ((pointDuality d b ha hb T basis bound q).evaluate i j x)
  weil := (pointDuality d b ha hb T basis bound q).weil

theorem half_adjoint (f : N) :
    (A₂).matrix ((t₂) f) = ((A₂).matrix f)ᴴ := by
  change (2:ℚ)⁻¹ • (A).matrix ((t) f.val) = ((2:ℚ)⁻¹ • (A).matrix f.val)ᴴ
  rw [TateQuotient.adjoint_matrix,conjTranspose_smul,star_trivial]

theorem lift_adjoint (f : q.HomDual w) : (t₂) ((lift₂) f) = (lift₂) ((t) f) :=
  Subtype.ext (map_add (t) f f)

theorem half_evaluation : Function.Injective (A₂).ev :=
  (A).halves_evaluation (N) (tw) q.halfPoint q.halfPoint_add (q.dual_evaluation w)

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

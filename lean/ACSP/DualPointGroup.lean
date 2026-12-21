import ACSP.DualReturnKernel
import ACSP.OddBetweenDivision
import ACSP.CurveQuotientRing

/-! # The dual on points and the rational matrices acting into it -/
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

abbrev Dual := (J → Points k) ⧸ q.dualReturn.ker

def dualMap : (J → Points k) →+ q.Dual := QuotientAddGroup.mk' _

theorem dual_onto : Function.Surjective q.dualMap := QuotientAddGroup.mk'_surjective _

def localChar (v : OddPlace F) : q.Dual →+ (standardGroup (I := I) v →+ Additive kˣ) :=
  QuotientAddGroup.lift _ ((Pi.evalAddMonoidHom _ v).comp q.dualReturn)
    (fun P h => congrFun (show q.dualReturn P = 0 from h) v)

def test (v : OddPlace F) : standardGroup (I := I) v →+ (q.Dual →+ Additive kˣ) where
  toFun y := (AddMonoidHom.eval y).comp (q.localChar v)
  map_zero' := AddMonoidHom.ext fun x => map_zero (q.localChar v x)
  map_add' y z := AddMonoidHom.ext fun x => map_add (q.localChar v x) y z

theorem separates (x : q.Dual) (h : ∀ v y, q.test v y x = 0) : x = 0 := by
  obtain ⟨P,rfl⟩ := q.dual_onto x
  apply (QuotientAddGroup.eq_zero_iff (N := q.dualReturn.ker) P).mpr
  exact (show q.dualReturn P = 0 from funext fun v => AddMonoidHom.ext fun y => h v y)

variable [DecidableEq J]

def dualCoordinate (s : J) : Points k →+ q.Dual :=
  q.dualMap.comp {
    toFun := fun x => Pi.single s x
    map_zero' := by simp
    map_add' := fun x y => by ext j; by_cases h : j = s <;> simp [h] }

theorem test_coordinate (s : J) (P : Points k) (v : OddPlace F)
    (y : standardGroup (I := I) v) :
    q.test v y (q.dualCoordinate s P) = q.coordinateTest v s P y := by
  exact DFunLike.congr_fun (q.dual_single s P v) y

variable (w : Omega k)
local notation "Mat" => Matrix J J Rational
local notation "ι" => integerMatrix J
local notation "ρ" => Omega.powerAction w J

abbrev HomDual := between ι ρ q.φ q.dualMap

variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

def dualMaps : DualMaps F I k X q.Dual (q.HomDual w) Mat where
  matrix := Between.matrix ι ρ q.φ q.dualMap
  ev := Between.point ι ρ q.φ q.dualMap
  test := q.test
  detect := q.separates
  factor := Between.factor q.onto_odd matrix_injective

theorem dual_faithful : Function.Injective (q.dualMaps w).matrix :=
  Between.faithful matrix_injective q.onto_odd

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

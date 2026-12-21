import ACSP.CurvePolarization

/-! # The point of the quotient given by a rational vector on the original power -/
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

open Hermitian.QuaternionModel
variable {I : Type} [Fintype I] [DecidableEq I] (d : I → Fˣ) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "Oᵥ" => ringAt v
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))
local notation "βᵥ" => Units.val (OddPlace.idele F (Subtype.val v))
local notation "Pᵥ" => ℚ_[OddPlace.p v]
namespace PrimeTate
variable (b : Basis J ℚ F) (ha : B.a = -1) (hb : B.b = -1)
    (T : CurveTates w) (basis : OddPlace.IntegerBasis b) (bound : TorsionBound k)
local notation "Cᵥ" => Nonempty.some (fits ha hb v (T (OddPlace.p v) (OddPlace.odd v)))
local notation "B₀" => PlaneTate.power (transport ha hb T basis bound) d


def columns : Vec I Kᵥ →+ (I × J → Fin 2 → Pᵥ) where
  toFun x t := v.inBasis b ((Cᵥ).transform (PlaneForm.localVector d v t.1 x)) t.2
  map_zero' := by
    funext t
    simp [PlaneForm.localVector,OddPlace.inBasis]
  map_add' x y := by
    funext t
    simp [PlaneForm.localVector,OddPlace.inBasis,smul_add]

omit [DecidableEq I] in
theorem projection (x : Vec I Kᵥ) (t : I × J) :
    (B₀).q (DFinsupp.single v x) t =
      (T v.p v.odd).point (columns d v b ha hb T x t) := by
  rw [PlaneTate.power,OddFamily.evaluate]
  change (T v.p v.odd).point (v.rowTrace ((Cᵥ).transform
    (algebraMap F Kᵥ (b.traceDual t.2) • PlaneForm.localVector d v t.1 x))) = _
  rw [map_smul]
  rfl

variable {X : Type} [AddCommGroup X]

def quotientPoint {p : ℕ} [Fact p.Prime] (L : PrimeTate w p) {P : TatePower F I k (I × J)}
    (q : TateQuotient P X) (y : I × J → Fin 2 → ℚ_[p]) : X :=
  q.φ (fun t => L.point ((P.index : ℚ)⁻¹ • y t))

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem component_formula {P : TatePower F I k (I × J)} (q : TateQuotient P X) (x : Vec I Kᵥ) :
    q.component v x = q.φ (P.q (DFinsupp.single v (((P.index : ℚ)⁻¹) • x))) := by
  let r := (P.index : ℚ)⁻¹
  have eq : r • (DFinsupp.single v x : OddVectors F I) = DFinsupp.single v (r • x) :=
    (map_rat_smul (DFinsupp.singleAddHom (fun w : OddPlace F => Vec I (FieldAt w)) v) r x).symm
  exact congrArg q.φ (congrArg P.q eq)

omit [DecidableEq I] in
theorem component_eq (q : TateQuotient (B₀) X) (x : Vec I Kᵥ) :
    q.component v x = quotientPoint (T v.p v.odd) q (columns d v b ha hb T x) := by
  rw [component_formula,quotientPoint]
  apply congrArg q.φ
  funext t
  rw [projection,map_rat_smul]
  rfl

end PrimeTate

end
end ACSP.Arithmetic.HamiltonSplit


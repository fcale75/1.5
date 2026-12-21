import ACSP.CurveTracePairing

/-! # Orthogonality of different summands at one rational prime -/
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
variable {X Z : Type} [AddCommGroup X] [AddCommGroup Z] [Module k Z] [IsAlgClosed k]



local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "ιᵥ" => algebraMap ℚ_[OddPlace.p v] (FieldAt v)

theorem cross_zero (a : F) (x : J → Pᵥ)
    (hx : ∑ j, σᵥ (b j) * ιᵥ (x j) = 0) (y : Kᵥ) :
    ∑ j, ∑ l, v.traceEntry b a j l * (x j * v.traceCoordinates b y l) = 0 := by
  calc
    _ = ∑ j, x j * v.localTrace (σᵥ (a * b j) * y) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← v.trace_contraction b,Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _
    _ = v.localTrace (σᵥ a * (∑ j, σᵥ (b j) * ιᵥ (x j)) * y) := by
      rw [Finset.mul_sum,Finset.sum_mul,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← v.local_smul,map_mul (σᵥ)]
      congr 1
      ring
    _ = 0 := by rw [hx,mul_zero,zero_mul,map_zero]

theorem plane_zero (a : F) (A : PlaneForm (PadicInt.subring v.p))
    (x : J → Fin 2 → Pᵥ) (hx : ∀ i, ∑ j, σᵥ (b j) * ιᵥ (x j i) = 0)
    (y : Fin 2 → Kᵥ) :
    ∑ j, ∑ l, v.traceEntry b a j l * A.form (x j) (v.inBasis b y l) = 0 := by
  let c := A.form ![1,0] ![0,1]
  calc
    _ = c * ((∑ j, ∑ l, v.traceEntry b a j l * (x j 0 * v.traceCoordinates b (y 1) l)) -
        (∑ j, ∑ l, v.traceEntry b a j l * (x j 1 * v.traceCoordinates b (y 0) l))) := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [A.coordinates,v.inBasis_eq,v.inBasis_eq]
      unfold c
      ring
    _ = 0 := by
      rw [cross_zero v b a (fun j => x j 0) (hx 0),cross_zero v b a (fun j => x j 1)
        (hx 1),sub_self,mul_zero]

omit [DecidableEq I] [IsAlgClosed k] in
theorem columns_zero (A : PlaneForm (PadicInt.subring v.p))
    (x : I × J → Fin 2 → Pᵥ) (hx : ∀ i t, ∑ j, σᵥ (b j) * ιᵥ (x (i,j) t) = 0)
    (y : Vec I Kᵥ) :
    traceMatrix d b A x (columns d v b ha hb T y) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact plane_zero v b (d i).val A (fun j => x (i,j)) (hx i)
    ((Cᵥ).transform (PlaneForm.localVector d v i y))

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

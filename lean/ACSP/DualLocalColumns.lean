import ACSP.TraceOrthogonal
import ACSP.DualDifferentPrimes

/-! # Tate columns at all the places above a rational prime -/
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



variable (q : TateQuotient (PlaneTate.power (transport ha hb T basis bound) d) X)

omit [DecidableEq I] [IsAlgClosed k] in
theorem other_columns {p : ℕ} [Fact p.Prime] (odd : Odd p) (eq : v.p = p)
    (x : Vec I (FieldAt v)) :
    ∃ z : I × J → Fin 2 → ℚ_[p],
      q.component v x = quotientPoint (T p odd) q z ∧
      ∀ t : OddPlace F, v ≠ t → ∀ [Algebra ℚ_[p] (FieldAt t)]
        [ContinuousSMul ℚ_[p] (FieldAt t)] [FiniteDimensional ℚ_[p] (FieldAt t)],
      ∀ i a, ∑ j, algebraMap F (FieldAt t) (b j) * algebraMap ℚ_[p] (FieldAt t) (z (i,j) a) = 0 := by
  subst p
  refine ⟨columns d v b ha hb T x,component_eq d v b ha hb T basis bound q x,?_⟩
  intro t ne _ _ _ i a
  let y := (Cᵥ).transform (PlaneForm.localVector d v i x)
  change ∑ j, algebraMap F (FieldAt t) (b j) *
    algebraMap ℚ_[v.p] (FieldAt t) (v.inBasis b y j a) = 0
  simp only [OddPlace.inBasis_eq]
  exact TraceProjection.other (K := ℚ_[v.p]) b (algebraMap F (FieldAt v))
    (algebraMap F (FieldAt t)) (v.dense_pair t ne) (y a)

theorem multiple_character (A : PlaneForm (PadicInt.subring v.p)) :
    ∃ u : (ringAt v)ˣ, ∀ (n : ℕ) (x y : Vec I (FieldAt v)),
      rationalCharacter v.p (v.nonzero k)
        ((n : Pᵥ) * traceMatrix d b A (columns d v b ha hb T x) (columns d v b ha hb T y)) =
      v.adjusted k 0 u (.ofAdd (Sp.form y (n • x))) := by
  obtain ⟨u,eq⟩ := PlaneForm.weighted_factor d v (transformed v (Cᵥ) A)
  refine ⟨u,fun n x y => ?_⟩
  rw [trace_columns,original_trace,eq,v.adjusted_apply,← v.local_smul]
  rw [← Nat.cast_smul_eq_nsmul (FieldAt v)]
  unfold Sp.form
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,map_natCast,pow_zero]
  congr 2
  ring

end PrimeTate
end
end ACSP.Arithmetic.HamiltonSplit

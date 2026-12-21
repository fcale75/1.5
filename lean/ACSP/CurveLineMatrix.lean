import ACSP.CurveTateLine

/-! # Right multiplication on one quaternionic coordinate -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion.Integrality
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open SplitUnitary Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T₀ : TatePower F I k J} {w : Omega k}
    {ρ : (B.hermitian d).group →* Matrix J J Rational}

variable (S : Choices B d) (v : OddPlace F)
local notation "Kᵥ" => FieldAt v
local notation "σᵥ" => algebraMap F (FieldAt v)
local notation "Cᵥ" => B.localModel (algebraMap F (FieldAt v))
local notation "Dᵥ" => B.completed v.val
local notation "dᵥ" => localDiagonal d (algebraMap F (FieldAt v))

variable {T : TatePower F I k (I × J)} (b : Basis J ℚ F)

namespace LineTate
variable (ha : B.a = -1) (hb : B.b = -1)


omit [Fintype J] [DecidableEq J] in
theorem single_add (s t : D) :
    singleMatrix B b (s+t) = singleMatrix B b s + singleMatrix B b t := by
  ext i j : 1
  simp [singleMatrix,mul_add]

omit [Fintype J] [DecidableEq J] in
theorem single_zero : singleMatrix B b 0 = 0 := by
  ext i j : 1
  simp [singleMatrix]

include ha hb in
theorem single_mul (s t : D) :
    singleMatrix B b (s*t) = singleMatrix B b t * singleMatrix B b s := by
  ext i j : 1
  change star (Hamilton.component B (b.coord i) (algebraMap F D (b j) * (s*t))) = _
  rw [← mul_assoc,← Hamilton.expand ha hb b (algebraMap F D (b j) * s),
    Finset.sum_mul,map_sum,star_sum,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc,Hamilton.coeff_mul,star_mul]
  rfl

theorem single_hamilton (r : Rational) :
    singleMatrix B b (Hamilton.extend ha hb r) = Matrix.scalar J (star r) := by
  ext i j : 1
  change star (Hamilton.component B (b.coord i)
    (algebraMap F D (b j) * Hamilton.extend ha hb r)) = _
  rw [Algebra.commutes,Hamilton.component_mul,Basis.coord_apply,Basis.repr_self_apply]
  by_cases e : i = j
  · subst j
    simp
  · simp [e,Ne.symm e,Matrix.scalar_apply]

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit


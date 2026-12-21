import ACSP.CurveLineGenerators
import ACSP.TraceProjection

/-! # Scalar multiplication in the trace-dual basis -/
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

variable (B) (w : Omega k)
    (L : ∀ v : OddPlace F, B.completed v.val →+ (J → Points k))
variable {B b w L} {s t : D}
variable (b) (f : ∀ v : OddPlace F, B.completed v.val →+ Points k)


theorem transposed (a : F) (i j : J) :
    b.traceDual.repr (a * b.traceDual i) j = b.coord i (b j * a) := by
  rw [Basis.traceDual_repr_apply,Basis.coord_apply]
  have e := b.traceDual.traceDual_repr_apply (b j * a) i
  rw [Basis.traceDual_traceDual] at e
  rw [e,Algebra.traceForm_apply,Algebra.traceForm_apply]
  congr 1
  ring

theorem dual_expansion (a : F) (i : J) (n : ℕ) (z : J → ℤ)
    (h : ∀ j, (z j : ℚ) = n • b.coord i (b j * a)) :
    ∑ j, z j • b.traceDual j = n • (a * b.traceDual i) := by
  conv_rhs => rw [← b.traceDual.sum_repr (a * b.traceDual i)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transposed,← smul_assoc,← h,Int.cast_smul_eq_zsmul ℚ]

def dualLine (v : OddPlace F) : B.completed v.val →+ (J → Points k) where
  toFun y i := f v (y * B.toLocal (algebraMap F (FieldAt v)) (algebraMap F D (b.traceDual i)))
  map_zero' := by funext i; simp
  map_add' := by intro y z; funext i; simp [add_mul]

omit [CharP k 2] in
theorem dual_scalar (a : F) (i : J) (n : ℕ) (z : J → ℤ)
    (h : ∀ j, (z j : ℚ) = n • b.coord i (b j * a)) (y : Dᵥ) :
    ∑ j, z j • dualLine b f v y j =
      dualLine b f v (n • (y * B.toLocal σᵥ (algebraMap F D a))) i := by
  let ψ : F →+ Points k := (f v).comp ((AddMonoidHom.mulLeft y).comp
    ((B.toLocal σᵥ).toAddMonoidHom.comp (algebraMap F D).toAddMonoidHom))
  have e := congrArg ψ (dual_expansion b a i n z h)
  rw [map_sum,map_nsmul] at e
  simp only [map_zsmul] at e
  change ∑ j, z j • ψ (b.traceDual j) = f v
    ((n • (y * B.toLocal σᵥ (algebraMap F D a))) *
      B.toLocal σᵥ (algebraMap F D (b.traceDual i)))
  rw [e,smul_mul_assoc,mul_assoc,← map_mul,← map_mul,map_nsmul]
  rfl

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit


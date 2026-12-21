import ACSP.CurveLineMatrix

/-! # Clearing denominators on a quaternionic line -/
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


/-- It suffices to match the two actions for one nonzero multiple. -/
def Matches (t : D) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∃ u : Matrix J J ℍ[ℤ], integerMatrix J u = n • singleMatrix B b t ∧
    ∀ (v : OddPlace F) (y : B.completed v.val),
    w.powerAction J u (L v y) = L v (n • (y * B.toLocal (algebraMap F (FieldAt v)) t))

theorem matches_zero : Matches B b w L 0 := by
  refine ⟨1,one_ne_zero,0,by rw [map_zero,single_zero,smul_zero],fun v y => ?_⟩
  rw [map_zero,map_zero,mul_zero,smul_zero,map_zero]
  rfl

variable {B b w L} {s t : D}

theorem Matches.add (hs : Matches B b w L s) (ht : Matches B b w L t) :
    Matches B b w L (s+t) := by
  obtain ⟨n,hn,u,hu,pu⟩ := hs
  obtain ⟨m,hm,z,hz,pz⟩ := ht
  refine ⟨m*n,mul_ne_zero hm hn,m • u + n • z,?_,fun v y => ?_⟩
  · rw [map_add,map_nsmul,map_nsmul,hu,hz,single_add,smul_add,mul_smul,mul_smul,smul_comm n m]
  rw [map_add,map_nsmul,map_nsmul]
  change m • w.powerAction J u (L v y) + n • w.powerAction J z (L v y) = _
  rw [pu,pz,← map_nsmul,← map_nsmul,← map_add,map_add (B.toLocal (algebraMap F (FieldAt v))),
    mul_add,smul_add,mul_smul,mul_smul,smul_comm n m]

include ha hb in
theorem Matches.mul (hs : Matches B b w L s) (ht : Matches B b w L t) :
    Matches B b w L (s*t) := by
  obtain ⟨n,hn,u,hu,pu⟩ := hs
  obtain ⟨m,hm,z,hz,pz⟩ := ht
  refine ⟨m*n,mul_ne_zero hm hn,z*u,?_,fun v y => ?_⟩
  · rw [map_mul,hz,hu,single_mul b ha hb,smul_mul_assoc,mul_smul_comm,mul_smul]
  rw [map_mul]
  change w.powerAction J z (w.powerAction J u (L v y)) = _
  rw [pu,pz,smul_mul_assoc,mul_assoc,map_mul,mul_smul]

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit


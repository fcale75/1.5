import ACSP.CurveLineMultiple

/-! # An integral quaternion acts on each elliptic curve separately -/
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


theorem integer_star (u : ℍ[ℤ]) :
    integerQuaternion (star u) = star (integerQuaternion u) := by
  ext <;> simp [integerQuaternion]

theorem power_scalar (w : Omega k) (u : ℍ[ℤ]) (x : J → Points k) (i : J) :
    w.powerAction J (Matrix.scalar J u) x i = w.integral u (x i) := by
  change ∑ j, w.integral ((Matrix.scalar J u) i j) (x j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [Matrix.scalar_apply,Matrix.diagonal_apply_ne _ h.symm,map_zero]
    rfl
  · simp

variable (b)
theorem matches_hamilton (h : ∀ (u : ℍ[ℤ]) (v : OddPlace F) (y : B.completed v.val) (i : J),
    w.integral u (L v y i) = L v
      (y * B.toLocal (algebraMap F (FieldAt v)) (Hamilton.extend ha hb (star (integerQuaternion u)))) i)
    (r : Rational) : Matches B b w L (Hamilton.extend ha hb r) := by
  obtain ⟨n,hn,u,hu⟩ := integer_multiple (star r)
  refine ⟨n,hn,Matrix.scalar J u,?_,fun v y => ?_⟩
  · rw [single_hamilton]
    ext i j : 1
    change integerQuaternion ((Matrix.scalar J u) i j) = n • (Matrix.scalar J (star r)) i j
    by_cases e : i = j
    · subst j; simpa using hu
    · simp [e,Matrix.scalar_apply]
  funext i
  rw [power_scalar,h,hu,star_nsmul,star_star,map_nsmul,map_nsmul,mul_smul_comm]

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit


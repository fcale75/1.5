import ACSP.CurveLineDual

/-! # The trace-dual formula gives the full scalar action of the number field -/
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


omit [DecidableEq J] in
theorem matrix_denominator (A : J → J → ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z : J → J → ℤ, ∀ i j, (z i j : ℚ) = n • A i j := by
  let f (p : J × J) := A p.1 p.2
  let n := ∏ p, (f p).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => (f p).den_ne_zero
  choose g hg using fun p => (show (f p).den ∣ n from
    Finset.dvd_prod_of_mem _ (Finset.mem_univ p))
  refine ⟨n,hn,fun i j => (g (i,j) : ℤ) * (A i j).num,fun i j => ?_⟩
  rw [nsmul_eq_mul,hg (i,j),Nat.cast_mul,mul_comm ((f (i,j)).den : ℚ),mul_assoc,
    Int.cast_mul,Int.cast_natCast]
  rw [show f (i,j) = A i j from rfl,Rat.den_mul_eq_num]

theorem matches_field (a : F) :
    Matches B b w (dualLine b f) (algebraMap F D a) := by
  obtain ⟨n,nz,z,h⟩ := matrix_denominator (fun i j => b.coord i (b j * a))
  refine ⟨n,nz,Matrix.of fun i j => (z i j : ℍ[ℤ]),?_,fun v y => ?_⟩
  · apply Matrix.ext
    intro i j
    change integerQuaternion (z i j) = n • star (Hamilton.component B (b.coord i)
      (algebraMap F D (b j) * algebraMap F D a))
    rw [map_intCast,← map_mul]
    ext <;> simp [Hamilton.component,h]
  funext i
  change ∑ j, w.integral (z i j) (dualLine b f v y j) = _
  rw [← dual_scalar v b f a i n (z i) (h i) y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_intCast,← zsmul_one]
  rfl

end LineTate

end
end ACSP.Arithmetic.HamiltonSplit


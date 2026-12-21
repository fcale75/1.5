import ACSP.CurveFirstFactor

/-! # An integral matrix on both powers acts through the quotient map -/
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
local notation "L" => FiniteIsometries.groups B d
local notation "δ" => FiniteIsometries.diagonal B d
local notation "Mat" => Matrix (I × J) (I × J) Rational
local notation "G" => Form.group (hermitian d B)
open Inversion HamiltonCurve Sp Sp.Parameter Matrix
open scoped Classical
variable {k X : Type} [Field k] [CharP k 2] [AddCommGroup X]
    {S : Choices B d} {T : TatePower F I k (I × J)} {w : Omega k}
    (q : TateQuotient T X)

namespace TateQuotient
variable [CharZero D] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
    (h : PowerTate T w S (Hamilton.action b ha hb d)) (i : I) (v : OddPlace F)

omit [DecidableEq I] [DecidableEq J] in
include T in
theorem divide_on_power (n : ℕ) (hn : n ≠ 0) (x : I × J → Points k) :
    ∃ y, n • y = x := by
  obtain ⟨m,om,z⟩ := power_odd x
  obtain ⟨a,rfl⟩ := T.onto m om x z
  refine ⟨T.q ((n : ℚ)⁻¹ • a),?_⟩
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn)]

theorem action_integral (u : q.integralRing w) (a : Matrix (I × J) (I × J) ℍ[ℤ])
    (lift : integerMatrix (I × J) a = u.val) (x : I × J → Points k) :
    q.action w u (q.φ x) = q.φ (w.powerAction _ a x) := by
  have spec : Descends (integerMatrix (I × J)) (w.powerAction _) q.φ u.val
      (q.action w u) := value_spec u
  obtain ⟨n,odd,z,hz,eq⟩ := spec
  have e : z = n • a := matrix_injective (by rw [hz,map_nsmul,lift])
  subst z
  obtain ⟨y,rfl⟩ := divide_on_power (T := T) n odd.pos.ne' x
  rw [map_nsmul,map_nsmul,← eq,map_nsmul,map_nsmul (w.powerAction _ a)]
  rfl

def keep (i : I) (x : I × J → Points k) (p : I × J) := if p.1 = i then x p else 0

omit [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k] in
theorem projection_on_power (x : I × J → Points k) :
    w.powerAction (I × J) (projectionLift J i) x = keep i x := by
  funext p
  change ∑ j, w.integral (projectionLift J i p j) (x j) = _
  rw [Finset.sum_eq_single p]
  · by_cases hp : p.1 = i <;> simp [projectionLift,keep,hp]
  · intro j _ ne
    simp [projectionLift,Ne.symm ne]
  · simp

local notation "pr" => q.action w (q.projector ha hb b h i)

theorem projector_quotient (x : I × J → Points k) : pr (q.φ x) = q.φ (keep i x) := by
  rw [q.action_integral _ (projectionLift J i) (lift_projection i),projection_on_power]

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit

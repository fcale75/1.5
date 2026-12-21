import ACSP.CurveFirstPoints

/-! # Projection to the first abelian subvariety on geometric points -/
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
def projector : q.integralRing w := ⟨_,q.projection ha hb b h i⟩
local notation "P" => q.projector ha hb b h i
local notation "e" => q.action w P


theorem projector_square (x : X) : e (e x) = e x := by
  have eq : P * P = P := by
    apply Subtype.ext
    change factorProjection J i * factorProjection J i = factorProjection J i
    rw [factorProjection,diagonal_mul_diagonal]
    congr 1
    funext t
    split <;> simp
  have f := congrArg (q.action w) eq
  rw [map_mul] at f
  exact DFunLike.congr_fun f x

theorem projector_line (x : FieldAt v) : e (q.line i v x) = q.line i v x := by
  let r := B.pointAt d i
  let α := Hamilton.action b ha hb d
  have eq : (1 : ℕ) • α r = (P + P - 1).val := by
    rw [one_smul]
    exact point_matrix ha hb b i
  have mem : (1 : ℕ) • α r ∈ q.integralRing w := by rw [eq]; exact (P + P - 1).property
  have t := q.tate_action h r 1 mem v (ReflectionRoot.shift i x)
  have fixed := shift_fixed i v S x
  conv_rhs at t => rw [one_smul]
  change Sp.act ((S.place v).factor.proj ((δ) r)) (ReflectionRoot.shift i x) = _ at fixed
  rw [fixed] at t
  have sub : (⟨_,mem⟩ : q.integralRing w) = P + P - 1 := Subtype.ext eq
  rw [sub,map_sub,map_add,map_one] at t
  let y := q.line i v x
  change e y + e y - y = y at t
  apply sub_eq_zero.mp
  apply q.isogeny.no_two
  change e y - y + (e y - y) = 0
  rw [sub_add_sub_comm,sub_eq_zero]
  exact sub_eq_iff_eq_add.mp t

def factorPoint : FieldAt v →+ (e).range :=
  (q.line i v).codRestrict _ fun x => ⟨_,q.projector_line ha hb b h i v x⟩

theorem factorPoint_zero (x : FieldAt v) :
    q.factorPoint ha hb b h i v x = 0 ↔ x ∈ ringAt v := by
  rw [← q.line_zero i v]
  exact ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit

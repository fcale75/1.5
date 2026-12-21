import ACSP.CurveFirstFactor

/-! # The reflection on the two factors of the quotient -/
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
local notation "P" => q.projector ha hb b h i
local notation "e" => q.action w P


def splitPoints : X ≃+ (e).range × (e).ker where
  toFun x := (⟨e x,x,rfl⟩,⟨x - e x,by
    change e (x - e x) = 0
    rw [map_sub,q.projector_square ha hb b h,sub_self]⟩)
  invFun z := z.1.val + z.2.val
  left_inv x := add_sub_cancel _ _
  right_inv := by
    rintro ⟨⟨_,x,rfl⟩,⟨y,hy⟩⟩
    change e y = 0 at hy
    have eq : e (e x + y) = e x := by
      rw [map_add,q.projector_square ha hb b h,hy,add_zero]
    refine Prod.ext (Subtype.ext eq) (Subtype.ext ?_)
    change e x + y - e (e x + y) = y
    rw [eq,add_sub_cancel_left]
  map_add' x y := by
    refine Prod.ext (Subtype.ext (map_add _ _ _)) (Subtype.ext ?_)
    change x + y - e (x+y) = (x - e x) + (y - e y)
    rw [map_add,sub_add_sub_comm]

theorem split_reflection (x : X) :
    q.splitPoints ha hb b h i (q.action w (P + P - 1) x) =
      ((q.splitPoints ha hb b h i x).1, -(q.splitPoints ha hb b h i x).2) := by
  rw [map_sub,map_add,map_one]
  have eq : e (e x + e x - x) = e x := by
    rw [map_sub,map_add,q.projector_square ha hb b h,add_sub_cancel_right]
  refine Prod.ext (Subtype.ext eq) (Subtype.ext ?_)
  change e x + e x - x - e (e x + e x - x) = -(x - e x)
  rw [eq,neg_sub]
  abel

theorem split_line (x : FieldAt v) :
    q.splitPoints ha hb b h i (q.line i v x) = (q.factorPoint ha hb b h i v x,0) := by
  have fixed := q.projector_line ha hb b h i v x
  refine Prod.ext (Subtype.ext fixed) (Subtype.ext ?_)
  change q.line i v x - e (q.line i v x) = 0
  exact sub_eq_zero.mpr fixed.symm

theorem evaluation_points :
    let a := q.factorPoint ha hb b h i v
    let x := v.fraction
    v.p • a (x*x) = a x ∧ v.p • a x = 0 ∧ a x ≠ a (-x) := by
  intro a x
  have nz : (v.p : FieldAt v) ≠ 0 := Nat.cast_ne_zero.mpr v.prime.ne_zero
  have eq : v.p • x = (1 : FieldAt v) := by
    rw [nsmul_eq_mul]
    exact mul_inv_cancel₀ nz
  have ker : ∀ t, a t = 0 ↔ t ∈ ringAt v := q.factorPoint_zero ha hb b h i v
  refine ⟨?_,?_,v.distinct a (fun t => (ker t).mp)⟩
  · rw [← map_nsmul,← smul_mul_assoc,eq,one_mul]
  · rw [← map_nsmul,eq,ker]
    exact (ringAt v).one_mem

end TateQuotient
end
end ACSP.Arithmetic.HamiltonSplit

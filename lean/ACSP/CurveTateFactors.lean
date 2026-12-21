import ACSP.CurveLineField

/-! # The whole matrix action from two maps of one elliptic curve -/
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


def Moves (u : ℍ[ℤ]) (e : AddMonoid.End (Points k)) : Prop :=
  ∀ (v : OddPlace F) (y : B.completed v.val),
    e (f v y) = f v (y * B.toLocal (algebraMap F (FieldAt v))
      (Hamilton.extend ha hb (star (integerQuaternion u))))

variable (w)
theorem moves_dual (u : ℍ[ℤ]) (h : Moves ha hb f u (w.integral u)) :
    u ∈ acts ha hb w (dualLine b f) := by
  intro v y i
  let a := algebraMap F D (b.traceDual i)
  let r := Hamilton.extend ha hb (star (integerQuaternion u))
  let σ := B.toLocal (algebraMap F (FieldAt v))
  change w.integral u (f v (y * σ a)) = f v (y * σ r * σ a)
  rw [h,mul_assoc,mul_assoc,← map_mul,← map_mul]
  exact congrArg (fun t => f v (y * σ t)) (Algebra.commutes (b.traceDual i) r)

end LineTate

open LineTate

/-- At each odd place, evaluate once on the curve. The coordinates of
the power are obtained by multiplying by trace-dual basis elements. -/
structure TateFactors {B : QuaternionModel F D} (ha : B.a = -1) (hb : B.b = -1)
    (b : Basis J ℚ F) (w : Omega k) (S : Choices B d) (T : TatePower F I k (I × J)) where
  point : ∀ v : OddPlace F, B.completed v.val →+ Points k
  row : ∀ (v : OddPlace F) (x : I → B.completed v.val) (i : I) (j : J),
    T.q (DFinsupp.single v (S.readRow v x)) (i,j) = dualLine b point v (x i) j
  left : Moves ha hb point qi w.left.endomorphism
  right : Moves ha hb point qj w.right.endomorphism

variable {S ha hb b}
set_option maxHeartbeats 600000 in
def TateFactors.toLine (A : TateFactors ha hb b w S T) : LineTate B b w S T where
  line := dualLine b A.point
  row := A.row
  compatibility := by
    have hi := A.left
    have hj := A.right
    rw [← integral_i] at hi
    rw [← integral_j] at hj
    have h := generated _ (moves_dual b ha hb w A.point qi hi)
      (moves_dual b ha hb w A.point qj hj)
    have H := matches_hamilton b ha hb (w := w) (L := dualLine b A.point) h
    intro t n u e v y
    exact Matches.compatible v (all_matches ha hb H (fun j =>
      matches_field b A.point (b j)) t) n u e y

theorem TateFactors.power (A : TateFactors ha hb b w S T) :
    PowerTate T w S (Hamilton.action b ha hb d) :=
  LineTate.power ha hb A.toLine


end
end ACSP.Arithmetic.HamiltonSplit


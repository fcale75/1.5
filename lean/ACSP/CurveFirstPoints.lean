import ACSP.CurveStabilizer
import ACSP.ExternalProduct

/-! # The torsion points used to evaluate sections -/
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


variable (i : I) (v : OddPlace F)

def shiftLine : FieldAt v →+ Vec I (FieldAt v) where
  toFun := ReflectionRoot.shift i
  map_zero' := by
    funext a
    rcases a with a|a <;> simp [ReflectionRoot.shift]
  map_add' x y := by
    funext a
    rcases a with a|a
    · simp [ReflectionRoot.shift]
    · by_cases e : a = i <;> simp [ReflectionRoot.shift,e]

def TateQuotient.line : FieldAt v →+ X :=
  (q.component v).comp (shiftLine i v)

omit [Fintype J] [DecidableEq J] in
theorem TateQuotient.line_zero (x : FieldAt v) :
    q.line i v x = 0 ↔ x ∈ ringAt v := by
  change q.component v (ReflectionRoot.shift i x) = 0 ↔ _
  rw [q.component_zero]
  constructor
  · intro mem
    simpa [ReflectionRoot.shift] using mem (.inr i)
  · intro hx a
    rcases a with a|a
    · exact (ringAt v).zero_mem
    · by_cases h : a = i <;> simp [ReflectionRoot.shift,h,hx]

theorem shift_fixed [CharZero D] (S : Choices B d) (x : FieldAt v) :
    Sp.act ((S.place v).factor.proj (reflection B d i)) (ReflectionRoot.shift i x) =
      ReflectionRoot.shift i x := by
  have eq : (S.place v).factor.proj (reflection B d i) = ReflectionRoot.turn i ^ 2 :=
    Subtype.ext (((S.reflect i).2 v).trans (ReflectionRoot.square i).symm)
  rw [eq,pow_two,Sp.act_mul,ReflectionRoot.fixed,ReflectionRoot.fixed]

end
end ACSP.Arithmetic.HamiltonSplit

import ACSP.HamiltonPointPull

/-! # Choosing the level from the integral endomorphism ring -/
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
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
open Inversion HamiltonCurve
variable {O : Subring (Matrix (I × J) (I × J) Rational)}



variable (d : I → Fˣ)
    (O : Subring (Matrix (I × J) (I × J) Rational))
    (full : Submodule.span ℚ (O : Set (Matrix (I × J) (I × J) Rational)) = ⊤)
    (c : ℕ)

/-- Choose only the subgroups at places above two from the order.
The odd splittings and scale are fixed before the quotient is formed. -/
def orderLevel : Choices B d :=
  let K := two_congruence B b d ha hb O.toAddSubgroup full c
  choices ha hb (OddPlace.idele F) K.choose K.choose_spec.1

theorem small_orderLevel :
    SmallLevel (orderLevel ha hb b d O full c) (Hamilton.action b ha hb d) O c :=
  (two_congruence B b d ha hb O.toAddSubgroup full c).choose_spec.2

variable {k Z X : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    [AddCommGroup Z] [Module k Z] [AddCommGroup X] {T : TateLevels F I k Z X}
attribute [local instance] OddPlace.prime_fact

structure WeilPairings (T : TateLevels F I k Z X) where
  exponent : ℕ
  unit : ∀ v : OddPlace F, (ringAt v)ˣ
  weil : ∀ (j : OddIndex) (v : OddPlace F) x y m n,
    (T.torsion j).label x = T.q v m → (T.torsion j).label y = T.q v n →
    (T.level j).Pairing x.toMul y.toMul
      (v.adjusted k exponent (unit v) (.ofAdd ((j.n : FieldAt v)^2 * Sp.form n m)))

def pair_orderLevel (M : WeilPairings T) : FinitePairing T (orderLevel ha hb b d O full c) where
  exponent := M.exponent
  unit := M.unit
  normalized := rfl
  weil := M.weil


end
end ACSP.Arithmetic.HamiltonSplit


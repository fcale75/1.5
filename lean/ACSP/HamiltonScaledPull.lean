import ACSP.HamiltonIntegralPullback

/-! # Composition after clearing denominators for rational isometries -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Topology
open NumberField IsDedekindDomain Filter Inversion Inversion.Integrality Matrix
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

variable {F D I J : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D] [Algebra F D]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B : QuaternionModel F D} {d : I → Fˣ}
    {O : Subring (Matrix (I × J) (I × J) Rational)} {P : Type} [AddCommGroup P]
local notation "Mat" => Matrix (I × J) (I × J) Rational
variable (ha : B.a = -1) (hb : B.b = -1) (b : Basis J ℚ F)
local notation "α" => Hamilton.action b ha hb d
local notation "Δ" => domain O α

variable {k N Z X : Type} [Field k] [AddCommGroup N] [Module k N]
    [AddCommGroup Z] [Module k Z] [AddCommGroup X]
    {T : TateLevels F I k Z X} {E : Evaluation k N Z}
    {S : Choices B d} {C : SquareClass O P}

namespace SquareClass
variable (A : OddTateTests S (Hamilton.action b ha hb d) O) (C : SquareClass O P) (e : ℕ)
  (pol : C.polar C.L = (2^e : ℕ) • polarization b d)
local notation "den" => S.denominators Δ


def cleared (g : Δ) (a : OddIndex) (h : (den).valid g a) : O :=
  ⟨a.n • (α) g.val⁻¹,A.cleared g a h⟩

include pol in
theorem admissible (g : Δ) (a : OddIndex) (h : (den).valid g a) :
    C.scales (cleared ha hb b A g a h) a :=
  C.at_isometry ha hb b g.val⁻¹ a _ rfl e pol

theorem cleared_one (a : OddIndex) :
    cleared ha hb b A 1 a ((den).one a) = a.n • (1 : O) := by
  apply Subtype.ext
  change a.n • (α) ((1 : Δ).val)⁻¹ = a.n • (1 : Mat)
  rw [Subgroup.coe_one,inv_one,map_one]

theorem cleared_mul (g h : Δ) (a b' : OddIndex) (hg : (den).valid g a)
    (hh : (den).valid h b') :
    cleared ha hb b A (g*h) (a*b') ((den).mul hg hh) =
      cleared ha hb b A h b' hh * cleared ha hb b A g a hg := by
  apply Subtype.ext
  change (a.n*b'.n) • (α) (g.val*h.val)⁻¹ = (b'.n • (α) h.val⁻¹) * (a.n • (α) g.val⁻¹)
  rw [_root_.mul_inv_rev,map_mul,Matrix.smul_mul,Matrix.mul_smul,mul_smul,smul_comm]

variable {ev : O →+* AddMonoid.End X} (L : C.Functorial T E ev)

include pol in
def finite (g : Δ) (a : OddIndex) (h : (den).valid g a) :=
  L.pull _ _ (admissible ha hb b A C e pol g a h)

theorem finite_one (a : OddIndex) (j : OddIndex) (x : T.middleAt E j) :
    ((finite ha hb b A C e pol L 1 a ((den).one a)).middle j x).val = x.val := by
  unfold finite
  have aux (u : O) (hu : C.scales u a) (eq : u = a.n • (1 : O)) :
      ((L.pull u a hu).middle j x).val = x.val := by
    subst u
    exact L.transition a _ j x
  exact aux _ _ (cleared_one ha hb b A a)

theorem finite_mul (g h : Δ) (a b' : OddIndex) (hg : (den).valid g a)
    (hh : (den).valid h b') (j : OddIndex) (x : T.middleAt E j) :
    ((finite ha hb b A C e pol L (g*h) (a*b') ((den).mul hg hh)).middle j x).val =
      ((finite ha hb b A C e pol L g a hg).middle (b'*j)
        ((finite ha hb b A C e pol L h b' hh).middle j x)).val := by
  unfold finite
  have aux (u : O) (hu : C.scales u (a*b'))
      (eq : u = cleared ha hb b A h b' hh * cleared ha hb b A g a hg) :
      ((L.pull u (a*b') hu).middle j x).val =
        ((finite ha hb b A C e pol L g a hg).middle (b'*j)
          ((finite ha hb b A C e pol L h b' hh).middle j x)).val := by
    subst u
    exact L.comp _ _ a b' _ _ _ j x
  exact aux _ _ (cleared_mul ha hb b A g h a b' hg hh)

end SquareClass
end
end ACSP.Arithmetic.HamiltonSplit

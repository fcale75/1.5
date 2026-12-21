import ACSP.HamiltonPoincareClass
import ACSP.DualIntegralMap

/-! # The homomorphism of the bundle, its kernel and its commutator -/
namespace ACSP.Arithmetic.HamiltonSplit
open Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton Module Matrix
open scoped Quaternion Matrix
noncomputable section
variable {F I J : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {O : Subring (Matrix (I × J) (I × J) Rational)}
    {P H : Type} [AddCommGroup P] [AddCommGroup H]
    {matrix : H →+ Matrix (I × J) (I × J) Rational}
local notation "Mat" => Matrix (I × J) (I × J) Rational

open Inversion
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {k X Y Z : Type} [Field k] [CharP k 2] [IsAlgClosed k] [AddCommGroup X]
    [AddCommGroup Y] [AddCommGroup Z] [Module k Z]
    {B : TatePower F I k (I × J)} {q : TateQuotient B X}
    {A : DualMaps F I k X Y H (Matrix (I × J) (I × J) Rational)}
    {b : Basis J ℚ F} {d : I → Fˣ}
namespace PrimeTate.Integral
variable (s : Integral A q (polarization b d)) (C : Picard O P A.matrix)


include s in
theorem polar : (C.square s.f).polar (C.square s.f).L =
    (2^(s.e+2) : ℕ) • polarization b d :=
  C.polar s.f b d s.e s.matrix

theorem bundle_pairing :
    A.OnLattices q s.unit (2^(s.e+3)) (C.hom (C.bundle s.f)) := by
  rw [C.eight s.f b d s.e s.matrix]
  exact s.eight

theorem bundle_matrix :
    A.matrix (C.hom (C.bundle s.f)) = (2^(s.e+3) : ℕ) • polarization b d := by
  rw [C.eight s.f b d s.e s.matrix,map_nsmul,s.matrix,pow_add,mul_comm,mul_smul]
  rfl

theorem bundle_kernel [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    (x : X) (hx : A.ev (C.hom (C.bundle s.f)) x = 0) : x = 0 :=
  (s.bundle_pairing C).injective (hx.trans (map_zero _).symm)

def weil {U : TateLevels F I k Z X} (same : U.q = q.component)
    (comm : A.ThetaPairing U (C.hom (C.bundle s.f))) : WeilPairings U :=
  (s.bundle_pairing C).weil same comm

end PrimeTate.Integral
end
end ACSP.Arithmetic.HamiltonSplit

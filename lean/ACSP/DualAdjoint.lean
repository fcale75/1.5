import ACSP.DualPairKernel

/-! # Conjugate transpose descends to homomorphisms into the dual -/
namespace ACSP.Arithmetic.HamiltonSplit.TateQuotient
open Hermitian Module Topology NumberField IsDedekindDomain Filter Inversion Sp Sp.Parameter
open HamiltonCurve Pole PrimeTate
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper
  OddPlace.prime_fact OddPlace.padicAlgebra OddPlace.scalar_continuous OddPlace.finite
open scoped Classical
variable {F I J k X : Type} [Field F] [NumberField F] [Fintype I]
    [Field k] [CharP k 2] [AddCommGroup X] {B : TatePower F I k J}
    (q : TateQuotient B X)

open Inversion.Integrality Hermitian.QuaternionModel.Hamilton Matrix
open scoped Quaternion
variable [Fintype J] [IsAlgClosed k]

variable [DecidableEq J] (w : Omega k)
local notation "Mat" => Matrix J J Rational
local notation "ι" => integerMatrix J
local notation "ρ" => Omega.powerAction w J

local notation "R" => q.isogeny.toPower

theorem kernel_adjoint {n : ℕ} (odd : Odd n) (a : Matrix J J ℍ[ℤ])
    (kill : ∀ P, n • q.φ P = 0 → q.dualMap (ρ a P) = 0)
    (P : J → Points k) (h : n • q.φ P = 0) : q.dualMap (ρ (star a) P) = 0 := by
  let N := q.isogeny.degree
  have e (z : J → Points k) : q.dualMap z = 0 ↔ q.dualReturn z = 0 :=
    QuotientAddGroup.eq_zero_iff (N := q.dualReturn.ker) z
  have test (x : X) (hx : (n*N) • x = 0) : q.dualReturn (ρ a (R x)) = 0 := by
    apply (e _).mp
    apply kill
    change n • q.isogeny.fromPower (R x) = 0
    rw [q.isogeny.composite,← mul_smul]
    exact hx
  choose Q t using fun j => divide_odd q.isogeny.odd (P j)
  have eq : N • Q = P := funext t
  have hz : (n*N) • q.φ Q = 0 := by rw [mul_smul,← map_nsmul,eq,h]
  have z := q.odd_adjoint w (odd.mul q.isogeny.odd) a test _ hz
  rw [q.return_forward,eq] at z
  exact (e _).mpr z

theorem integer_adjoint (a : Matrix J J ℍ[ℤ]) : ι (star a) = (ι a)ᴴ :=
  Matrix.ext fun i j => LineTate.integer_star (a j i)


variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]

local notation "μ" => DualMaps.matrix (q.dualMaps w)

theorem adjoint_exists (f : q.HomDual w) : ∃ g : q.HomDual w, μ g = (μ f)ᴴ := by
  obtain ⟨n,o,a,ha,he⟩ := Between.spec f
  refine Between.criterion («ι» := ι) (E := ρ) (ψ := q.dualMap) q.onto_odd o
    (star a) (x := (μ f)ᴴ) ?_ (q.kernel_adjoint w o a ?_)
  · change ι a = n • μ f at ha
    rw [integer_adjoint,ha,conjTranspose_nsmul]
  intro P h
  rw [he,← map_nsmul,h,map_zero]

def adjoint : q.HomDual w →+ q.HomDual w where
  toFun f := (q.adjoint_exists w f).choose
  map_zero' := q.dual_faithful w (by
    rw [(q.adjoint_exists w 0).choose_spec,map_zero,conjTranspose_zero])
  map_add' f g := q.dual_faithful w (by
    let g' := (q.adjoint_exists w g).choose
    let f' := (q.adjoint_exists w f).choose
    exact ((q.adjoint_exists w (f+g)).choose_spec.trans
      ((congrArg Matrix.conjTranspose (map_add μ f g)).trans (conjTranspose_add _ _))).trans
      ((congrArg₂ (· + ·) (q.adjoint_exists w f).choose_spec
        (q.adjoint_exists w g).choose_spec).symm.trans (map_add μ f' g').symm))

theorem adjoint_matrix (f : q.HomDual w) : μ (q.adjoint w f) = (μ f)ᴴ :=
  (q.adjoint_exists w f).choose_spec

theorem adjoint_twice (f : q.HomDual w) : q.adjoint w (q.adjoint w f) = f := by
  apply q.dual_faithful w
  rw [adjoint_matrix,adjoint_matrix,conjTranspose_conjTranspose]

end
end ACSP.Arithmetic.HamiltonSplit.TateQuotient

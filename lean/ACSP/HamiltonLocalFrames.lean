import ACSP.HamiltonPrimeLevels
import ACSP.FrameFourthPower

/-! # Theorem A by restriction with the complete linear system of a fourth power -/
namespace ACSP.Arithmetic
open Hermitian Hermitian.QuaternionModel Module Topology NumberField IsDedekindDomain Filter
open Matrix SplitUnitary Sp Sp.Parameter
open scoped Quaternion Matrix
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero Regular.normed
  Regular.algebra Regular.complete Regular.conjugation FiniteIdeles.proper

namespace HamiltonSplit

open Inversion Kernel TensorProduct
attribute [local instance] OddProduct.symplectic_topology Kernel.conjugation Kernel.conjugation_continuous

variable {F D W₀ : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [CharZero D] [AddCommGroup W₀] [Module D W₀] [FiniteDimensional D W₀]
    {B : QuaternionModel F D} {H : Form D W₀} {σ : F →+* ℝ} {e : W₀} {a : F} {m : ℕ}
    (sig : Signature H σ e a) (dim : 3 + m = finrank D W₀)


variable {k N Z : Type} [Field k] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} [FiniteDimensional k R]

variable {V : Inversion.Cover k}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

local notation "c" => FiniteKernel.exponent k R
local notation "factors" => PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c

local notation "S₁" => orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c
local notation "sm₁" => small_orderLevel ha hb b (Signature.diagonal sig m)
  (TateQuotient.integralRing q w) (TateQuotient.full q w) c


variable {P₀ H₀ X₁ : Type} [AddCommGroup P₀] [AddCommGroup H₀] [AddCommGroup X₁]
    (A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational))
    (pic : Picard (q.integralRing w) P₀ A.matrix)
attribute [local instance] finite_matrix_torsionFree

variable (curve : PrimeTate.CurvePullback (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) A q)

local notation "s₀" => PrimeTate.Representative.integral (PrimeTate.CoordinateDuality.representative (PrimeTate.CurvePullback.coordinates curve))
local notation "C₀" => Picard.square pic (PrimeTate.Integral.f (s₀))
local notation "e₀" => (PrimeTate.Integral.e (s₀) + 2)
local notation "pol" => PrimeTate.Integral.polar (s₀) pic
local notation "φ" => Picard.hom pic (Picard.bundle pic (PrimeTate.Integral.f (s₀)))

set_option maxHeartbeats 6000000 in
theorem hamilton_local_frames [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (root : LocalFunctions.Root k P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    (Q : V.Square)
    {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (E' : Evaluation k U W) (s : U →ₗ[k] U)
    (products :
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
        ∃ G : FactorRestriction (A := P.action) r Q E' s T₁ root.Y,
          ∀ j : OddIndex, j.n.Prime →
            Nonempty (PrimeRestriction G
              (q.action w (q.projector ha hb b (factors).power i)).range.subtype
              (root.functions.value root.M) j)) :
    Conclusion S₁ i ρ k := by
  exact hamilton_restriction sig dim ha hb b w basis q A pic curve same L₀
    comm ι kernel rr test J₀ root.fourthPower Q E' s products

end
end HamiltonSplit
end
end ACSP.Arithmetic

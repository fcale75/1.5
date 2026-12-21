import ACSP.QuotientChangeLevel
import ACSP.HamiltonKernelCase

/-! # Theorem A with the initial kernel constructed before the choice at two -/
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


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
local notation "hnorm" => hamilton_positive_norm ha hb σ
local notation "ρ" => isometryDiagonal sig hnorm dim

section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀]
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
open scoped CategoryTheory.MonObj
attribute [local instance] QuotientGeometry.zg QuotientGeometry.zc QuotientGeometry.zp QuotientGeometry.jm QuotientGeometry.rm
attribute [local instance] QuotientGeometry.FullPower.ringR QuotientGeometry.FullPower.groupPic
set_option maxHeartbeats 1350000
set_option Elab.async false

variable [IsTotallyReal F]

theorem kernelCase_of_labels (labelPts : q.Dual ≃+ X₁) (labelHom : H₀ →+ q.HomDual w)
    (mat : ∀ f, (q.dualMaps w).matrix (labelHom f) = A.matrix f)
    (ev : ∀ f x, labelPts ((q.dualMaps w).ev (labelHom f) x) = A.ev f x)
    (tests : ∀ v z β, A.test v z (labelPts β) = q.test v z β) :
    kernelCase (i := i) sig dim ha hb b w basis q A pic curve := by
  intro X _ _ _ Λ A₀ _ _ _ 𝒜 _ j _ L M T₂ α _ geo _ f real values agree embed inj levels
    reps pullData firstData powerData Zdual _ _ labelDual degrees cover dimension aff
    fullData model T₁ hsame L₀ coord n fac lev small ell
    T K U₀ L' J _ _ _ _ _ _ _ C C' T' K' _ _ C'' Y₀ test J₀
  have : AlgebraicGeometry.IsIntegral (geo.changeLevel fac.power).Z.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral geo.Z.left)
  exact coordinateCase_of_labels (Y₀ := Y₀) (J := J) (i := i)
    sig dim ha hb b w basis q A pic curve labelPts labelHom mat ev tests
    (X := X) (𝒜 := 𝒜) (Zdual := Zdual) j L M T₂ α (geo.changeLevel fac.power)
    f real values agree embed inj levels reps pullData (geo.selectedAt fac.power firstData)
    (geo.fullAt powerData fac.power) labelDual
    (geo.degreeAt powerData labelDual fac.power degrees) cover dimension aff
    (geo.curveAt powerData fac.power ell) coord.original test J₀

local notation "D₁" => TateQuotient.dualMaps q w
local notation "d₁" => PrimeTate.pointDuality (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

theorem hamilton_kernel_coordinates (classes : Picard (q.integralRing w) P₀ (D₁).matrix) :
    kernelCase (i := i) sig dim ha hb b w basis q D₁ classes d₁ :=
  kernelCase_of_labels (i := i) sig dim ha hb b w basis q D₁ classes d₁
    (AddEquiv.refl _) (AddMonoidHom.id _) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

end
end HamiltonSplit
end
end ACSP.Arithmetic

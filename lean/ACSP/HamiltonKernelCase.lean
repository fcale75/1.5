import ACSP.HamiltonCoordinates
import ACSP.InitialPolarKernel

/-! # Choosing the kernel coordinates before choosing the level at two -/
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
set_option maxHeartbeats 24000000
set_option Elab.async false

variable [IsTotallyReal F]

/-- Begin with the fixed odd-place data. The finite algebra of the kernel
determines the exponent for the eventual choice at two. -/
def kernelCase : Prop :=
  ∀
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X.left ⟶ Proj 𝒜) [IsClosedImmersion j]
    (L M : X.left.Modules)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L) [IsIso α]
    (geo : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i (PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis
      (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m) (q.integralRing w) (q.full w) 0).power s₀ pic X M)

    [AlgebraicGeometry.IsIntegral geo.Z.left]
    (f : q.integralRing w → (geo.Z ⟶ geo.Z))
    (real : ∀ u, OddCohomology.realizes geo.V₀ (q.action w) u (f u))
    (values : PicardValues (X := geo.Z) (geo.downstairs (pic.bundle (s₀).f)) P₀)
    (agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L))
    (embed : X₁ →+ P₀) (_inj : Function.Injective embed)
    (levels : ∀ l, affineAcyclic (OddCohomology.bundle M l))
    (reps : PicardRepresentatives geo.V₀ geo.downstairs pic.inv
      (fun a => embed.comp (A.ev (pic.hom a))))
    (pullData : ∀ t : geo.Z ⟶ geo.Z, Nonempty ((Scheme.Modules.pullback t.left).obj
      (geo.downstairs (pic.bundle (s₀).f)) ≅ geo.downstairs (values.value t)))
    (firstData : QuotientGeometry.SelectedGeometry geo)
    (powerData : QuotientGeometry.FullPower geo)
    {Zdual : Over (Spec (CommRingCat.of k))} [GrpObj Zdual] [IsProper Zdual.hom]
    (labelDual : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Zdual))
    (degrees : QuotientGeometry.DualDegrees geo powerData labelDual)
    (cover : Atlas geo.Z.left (inverseMap geo.Z)
      (OddCohomology.identityPoint geo.Z (IsLocalRing.closedPoint k)))
    (_dimension : powerData.mumford.firstDimension)
    (aff : ∀ l, affineAcyclic (OddCohomology.bundle (geo.downstairs (pic.bundle (s₀).f)) l)),
    let fullData := geo.cech_of_index f real values agree reps pullData T₂ levels firstData cover aff
    let model : PicardModel (X := geo.Z) C₀ (q.action w) (geo.downstairs (pic.bundle (s₀).f)) := ⟨geo.V₀,f,real,values,agree⟩
    let T₁ := fullData.levels q model
    let hsame : T₁.q = q.component := rfl
    let L₀ := fullData.pulls q model
    let coord := degrees.coordinates firstData (reps.line _)
    let n := FiniteKernel.exponent k coord.R
    let fac := (PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis
      (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m) (q.integralRing w) (q.full w) n)
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    let small := small_orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    ∀ (_factors : QuotientGeometry.CurveFactors geo powerData)
    {T K U₀ L' J : Type} [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension coord.R T K}
    {C' : ThetaExtension (coord.R ⊗[k] coord.R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K']
    {C'' : ThetaExtension (coord.R ⊗[k] (coord.R ⊗[k] coord.R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''}
    (_test : Y₀.TangentTest)
    (_J₀ : let tests := ((q.points fac.power hsame).tests (q.coordinates T₁ hsame) (q.full w))
          FactorThetaSections ha hb b tests small
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J),
    Conclusion lev i ρ k

end
end HamiltonSplit
end
end ACSP.Arithmetic

import ACSP.HamiltonCoherentIndex
import ACSP.QuotientPicardFunctors
import ACSP.PicardSquareAgreement
import ACSP.DualTwistCompatibility

/-! # Theorem A from Picard representability and the action on the dual -/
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

variable (dual : q.integralRing w → X₁ →+ X₁)

def picardFunctorCase : Prop :=
  ∀
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X.left ⟶ Proj 𝒜) [IsClosedImmersion j]
    (L M : X.left.Modules)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L) [IsIso α]
    (source : LineQuotient (sig := sig) (ha := ha) (hb := hb) i (PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis
      (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m) (q.integralRing w) (q.full w) 0).power s₀ pic X M),
    let geo := source.geometry
    ∀ [AlgebraicGeometry.IsIntegral geo.Z.left]
    (f : q.integralRing w → (geo.Z ⟶ geo.Z))
    (real : ∀ u, OddCohomology.realizes geo.V₀ (q.action w) u (f u))
    (embed : X₁ →+ P₀) (_inj : Function.Injective embed)
    (reps : PicardRepresentatives geo.V₀ geo.downstairs pic.inv
      (fun a => embed.comp (A.ev (pic.hom a))))
    (onto : ∀ L : geo.Z.left.Modules, LocalFrameMap.locallyFreeOne L →
      ∃ x, Nonempty (L ≅ geo.downstairs x))
    (products : PicardProducts geo.Z)
    (_actionDual : ∀ u y, (reps.system onto).pullClass (reps.system onto) (f u).left (embed y) =
      embed (dual u y))
    (firstIndex : QuotientGeometry.SelectedRepresented geo)
    (allIndex : QuotientGeometry.FullRepresented geo),
    let values := products.values (reps.system onto) (pic.bundle (s₀).f)
    let pullData := products.realize reps onto (pic.bundle (s₀).f)
    let selected := firstIndex.cohomology geo
    let _ := selected.pp
    let _ := selected.pi
    let full := allIndex.cohomology geo
    let firstData := selected.toGeometry geo
    let powerData := full.toPower geo
    ∀
    {Zdual : Over (Spec (CommRingCat.of k))} [GrpObj Zdual] [IsProper Zdual.hom]
    (labelDual : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Zdual))
    (degrees : QuotientGeometry.DualDegrees geo powerData labelDual)
    (cover : Atlas geo.Z.left (inverseMap geo.Z)
      (OddCohomology.identityPoint geo.Z (IsLocalRing.closedPoint k))),
    let levels := OddCohomology.allAcyclic (Z := X) T₂.free_square
    let aff := OddCohomology.allAcyclic (Z := geo.Z) (reps.line (pic.bundle (s₀).f))
    ∃ agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L),
    let fullData := geo.cech_of_index f real values agree reps pullData T₂ levels firstData cover aff
    let coord := degrees.coordinates firstData (reps.line _)
    let n := FiniteKernel.exponent k coord.R
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    let _ : IsMonHom (degrees.associated (pic.bundle (s₀).f)) := degrees.hom _
    let _ : IsLocalRing coord.R := degrees.origin_local firstData (reps.line _)
    ∀ (_factors : QuotientGeometry.CurveFactors geo powerData)
      (h : fullData.picardKernel coord)
      (_separates : fullData.detectsFirstOrder coord h),
    Conclusion lev i ρ k

theorem picardFunctorCase_of_index
    (faith : Function.Injective A.ev)
    (comp : ∀ u a x, A.ev (pic.hom (pic.pull u a)) x =
         dual u (A.ev (pic.hom a) (q.action w u x)))
    (proof : coherentIndexCase (i := i) sig dim ha hb b w basis q A pic curve) :
    picardFunctorCase (i := i) sig dim ha hb b w basis q A pic curve dual := by
  intro X _ _ _ Λ A₀ _ _ _ 𝒜 _ j _ L M T₂ α _ source geo _ f real embed inj
    reps onto products actionDual firstIndex allIndex values pullData selected proper integral
    full firstData powerData Zdual _ _ labelDual degrees cover levels aff
  have agree (u) : values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L) :=
    pic.symmetric_twice (ev := A.ev) faith inj reps onto u (f u) (q.action w u) (dual u)
      (real u) (comp u) (actionDual u) (C₀).L (C₀).symmetric
  refine ⟨agree,?_⟩
  intro fullData coord n lev hom localRing ell h sep
  exact proof (X := X) (𝒜 := 𝒜) (Zdual := Zdual) j L M T₂ α source
    f real values agree embed inj reps pullData selected full labelDual degrees cover ell h sep

local notation "D₁" => TateQuotient.dualMaps q w
local notation "d₁" => PrimeTate.pointDuality (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

local notation "dualPull" => PrimeTate.pullTwist (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

theorem hamilton_picard_functor (classes : Picard (q.integralRing w) P₀ (D₁).matrix) :
    picardFunctorCase (i := i) sig dim ha hb b w basis q D₁ classes d₁ dualPull :=
  picardFunctorCase_of_index (i := i) sig dim ha hb b w basis q D₁ classes d₁ dualPull
    (q.dual_evaluation w)
    (fun u => classes.picard_pull_point (D₁).ev u (q.action w u) ((dualPull) u)
      (q.pullHom w u) (q.pullHom_matrix w u)
      (PrimeTate.pullHom_formula (Signature.diagonal sig m) b ha hb
        (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q u))
    (hamilton_coherent_index (i := i) sig dim ha hb b w basis q classes)

end
end HamiltonSplit
end
end ACSP.Arithmetic

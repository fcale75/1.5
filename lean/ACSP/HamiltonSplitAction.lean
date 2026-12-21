import ACSP.HamiltonDualAction
import ACSP.RestrictedSquareIso
import ACSP.ProjectiveComplement
import ACSP.ComplementIndex
import ACSP.CurvePowerComplement
import ACSP.QuotientComplement

/-! # Theorem A on a split quotient with one projective embedding

The symmetric root, linearization, tensor square, affine cover and embedding
of the complementary factor are constructed from the original quotient. -/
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

open IntegralRows

def splitActionCase : Prop :=
  ∀
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜]
    (M : X.left.Modules)
    (source : LineQuotient (sig := sig) (ha := ha) (hb := hb) i (PlaneTate.factors (PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis
      (HamiltonCurve.torsion_bound k)) (Signature.diagonal sig m) (q.integralRing w) (q.full w) 0).power s₀ pic X M),
    let geo := source.geometry
    ∀ [AlgebraicGeometry.IsIntegral geo.Z.left]
    (eZ : geo.Z.left ⟶ Proj 𝒜) [IsClosedImmersion eZ]
    (f : q.integralRing w → (geo.Z ⟶ geo.Z))
    (real : ∀ u, OddCohomology.realizes geo.V₀ (q.action w) u (f u))
    (embed : X₁ →+ P₀) (_inj : Function.Injective embed)
    (reps : PicardRepresentatives geo.V₀ geo.downstairs pic.inv
      (fun a => embed.comp (A.ev (pic.hom a))))
    (onto : ∀ L : geo.Z.left.Modules, LocalFrameMap.locallyFreeOne L →
      ∃ x, Nonempty (L ≅ geo.downstairs x))
    (products : PicardProducts geo.Z)
    (_actionDual : ∀ u y, (reps.system onto).pullClass (reps.system onto) (f u).left (embed y) =
      embed (dual u y)),
    let L := (Scheme.Modules.pullback geo.j.left).obj (geo.downstairs (C₀).L)
    ∃ (T₂ : TensorSquare L M) (cover : Atlas geo.Z.left (inverseMap geo.Z)
      (OddCohomology.identityPoint geo.Z (IsLocalRing.closedPoint k))),
    ∀ (firstIndex : QuotientGeometry.SelectedRepresented geo)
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
    (inclusion : dualInPicard labelDual embed products geo.downstairs),
    let levels := OddCohomology.allAcyclic (Z := X) T₂.free_square
    let aff := OddCohomology.allAcyclic (Z := geo.Z) (reps.line (pic.bundle (s₀).f))
    ∃ agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L),
    let fullData := geo.cech_of_index f real values agree reps pullData T₂ levels firstData cover aff
    let coord := degrees.coordinates firstData (reps.line _)
    let n := FiniteKernel.exponent k coord.R
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    let _ : IsMonHom (degrees.associated (pic.bundle (s₀).f)) := degrees.hom _
    let _ : IsLocalRing coord.R := degrees.origin_local firstData (reps.line _)
    ∀ (_factors : QuotientGeometry.CurveFactors geo powerData),
    let relative := CechData.relative_of_dual (δ := fun a => A.ev (pic.hom a)) reps onto
      (pic.bundle (s₀).f) (degrees.associated _) (degrees.action _) inclusion fullData
    let h := fullData.kernel_of_relative coord relative
    ∀ (_separates : fullData.detectsFirstOrder coord h),
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H)

theorem splitActionCase_of_dual
    (proof : dualActionCase (i := i) sig dim ha hb b w basis q A pic curve dual) :
    splitActionCase (i := i) sig dim ha hb b w basis q A pic curve dual := by
  intro X _ _ _ Λ A₀ _ _ _ 𝒜 _ M source geo _ eZ _ f real embed inj
    reps onto products actionDual L
  obtain ⟨⟨T⟩,α,iso⟩ := reps.square_iso (C₀).L geo.j (C₀).symmetric source.restriction
  have := complement_embedding eZ geo.j geo.r geo.split
  obtain ⟨cover⟩ := quotient_atlas eZ
  refine ⟨T,cover,?_⟩
  intro firstIndex allIndex values pullData selected proper integral full firstData
    powerData Zdual _ _ labelDual degrees inclusion
  exact proof (X := X) (𝒜 := 𝒜) (Zdual := Zdual) (geo.j.left ≫ eZ) L M T α source
    f real embed inj reps onto products actionDual firstIndex allIndex labelDual degrees
    inclusion cover

end
end HamiltonSplit
end
end ACSP.Arithmetic

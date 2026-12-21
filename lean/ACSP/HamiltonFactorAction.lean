import ACSP.HamiltonSplitAction
import ACSP.QuotientFactorMaps

/-! # Theorem A with the index theorem on the complementary power -/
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


open Index LocalFrameMap
attribute [local instance] TateQuotient.FactorMaps.group TateQuotient.FactorMaps.proper
  TateQuotient.FactorMaps.integral TateQuotient.FactorMaps.im TateQuotient.FactorMaps.bm
  TateQuotient.FactorMaps.jm TateQuotient.FactorMaps.rm
  ComplementIndex.ringR ComplementIndex.groupPic
local notation "tp" => PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w)
  basis (HamiltonCurve.torsion_bound k)
local notation "powerData₀" => PlaneTate.power tp (Signature.diagonal sig m)
local notation "h₀" => TateFactors.power (PlaneTate.factors (tp) (Signature.diagonal sig m)
  (q.integralRing w) (q.full w) 0)
local notation "proj₀" => TateQuotient.action q w (TateQuotient.projector q ha hb b (h₀) i)

variable {Z : Over (Spec (CommRingCat.of k))} [GrpObj Z] [IsProper Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left]
    (system : PicardSystem Z.left P₀)
    (V₀ : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Z))
    (embed : X₁ →+ P₀) (products : PicardProducts Z)
    (f : q.integralRing w → (Z ⟶ Z))
    (real : ∀ u, OddCohomology.realizes V₀ (q.action w) u (f u))
    (reps : PicardRepresentatives V₀ system.rep pic.inv
      (fun a => embed.comp (A.ev (pic.hom a))))

def factorActionCase : Prop :=
  ∀ {Y P : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj P]
    [IsProper Y.hom] [IsReduced Y.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (eZ : Z.left ⟶ Proj 𝒜) [IsClosedImmersion eZ]
    (u : Multiplicative (J₁ × Complement i → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))
    (U : Multiplicative ((Fin 3 ⊕ Fin m) × J₁ → HamiltonCurve.Points k) ≃*
      (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ P))
    (p : P ⟶ Z) [IsMonHom p]
    (full₀ : ∀ x, U (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x)))
    (quot : translationQuotient p U (powerData₀).subgroup)
    (positive : i ≠ .inl 0)
    (maps : TateQuotient.FactorMaps i u U V₀ (proj₀))
    (D₀ : ComplementIndex (I := J₁) i Y)
    (natural : ∀ L, let g := factorColumns (complementPosition (I := J₁) i) (powerData₀).index
      D₀.ρ (D₀.data.polar (system.pullClass D₀.system (maps.inc ≫ p).left L)) =
        gᴴ * A.matrix (pic.hom L) * g),
    let _ := SquareZero.comm_of_points u
    let _ := SquareZero.comm_of_points V₀
    let M := (Scheme.Modules.pullback maps.j.left).obj (system.rep (pic.bundle (s₀).f))
    let source := D₀.restriction (sig := sig) (ha := ha) (hb := hb) (h := h₀)
      («s₀» := s₀) (C := pic) system p maps.inc maps.back maps.j maps.r u U V₀
      positive maps.split full₀ quot maps.pos maps.dropEq maps.proj natural
    let geo := source.geometry
    let _ : AlgebraicGeometry.IsIntegral geo.Z.left := inferInstanceAs (AlgebraicGeometry.IsIntegral Z.left)
    let onto := system.onto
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
    let levels := OddCohomology.allAcyclic (Z := maps.part) T₂.free_square
    let aff := OddCohomology.allAcyclic (Z := geo.Z) (reps.line (pic.bundle (s₀).f))
    ∃ agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L),
    let fullData := geo.cech_of_index f real values agree reps pullData T₂ levels firstData cover aff
    let coord := degrees.coordinates firstData (reps.line _)
    let n := FiniteKernel.exponent k coord.R
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    let _ : IsMonHom (degrees.associated (pic.bundle (s₀).f)) := degrees.hom _
    let _ : IsLocalRing coord.R := degrees.origin_local firstData (reps.line _)
    ∀ (_factors : QuotientGeometry.CurveFactors geo powerData),
    let relative := @CechData.relative_of_dual k P₀ X₀ X₁ _ _ _ _
      geo.Z Zdual _ _ geo.V₀ labelDual geo.downstairs embed products pic.inv
      (fun a => A.ev (pic.hom a)) reps onto _ _ _ (pic.bundle (s₀).f)
      (degrees.associated _) (degrees.hom _) (degrees.action _) inclusion fullData
    let h := fullData.kernel_of_relative coord relative
    ∀ (_separates : fullData.detectsFirstOrder coord h),
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H)


theorem factorActionCase_of_split
    (proof : splitActionCase (i := i) sig dim ha hb b w basis q A pic curve dual)
    (inj : Function.Injective embed)
    (actionDual : ∀ u y, system.pullClass system (f u).left (embed y) = embed (dual u y)) :
    factorActionCase (i := i) sig dim ha hb b w basis q A pic curve system V₀ embed
      products f real reps := by
  intro Y P _ _ _ _ Λ A₀ _ _ _ 𝒜 _ eZ closed u U p _ full₀ quot positive maps D₀ natural
    commY commZ M source geo integral onto
  let jZ : geo.Z.left ⟶ Proj 𝒜 := eZ
  have : IsClosedImmersion jZ := closed
  exact proof (X := maps.part) (𝒜 := 𝒜) M source jZ f real embed inj reps onto products actionDual

end
end HamiltonSplit
end
end ACSP.Arithmetic

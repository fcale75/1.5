import ACSP.HamiltonFactorAction
import ACSP.ComplementEllipticIndex
import ACSP.EllipticIndexFactors
import ACSP.SelectedEllipticIndex

/-! # Theorem A using the intrinsic index data of the three elliptic powers -/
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


open HamiltonCurve PicardSystem TateQuotient.CurveMap
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
    {C : Type} [AddCommGroup C]
    {c : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)}
    {R : PicardSystem E.left C} {O : OriginClass c R}
    (polar : TateQuotient.coordinatePullbacks q w V₀ system O (fun a => A.matrix (pic.hom a)))

def indexActionCase : Prop :=
  ∀ {Y P : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj P]
    [IsProper Y.hom] [IsReduced Y.left] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (eZ : Z.left ⟶ Proj 𝒜) [IsClosedImmersion eZ]
    (z : ((Fin 3 ⊕ Fin m) × J₁) → (P ⟶ E)) [zm : ∀ j, IsMonHom (z j)]
    (prod : IsLimit (Fan.mk (f := fun _ : ((Fin 3 ⊕ Fin m) × J₁) => E) P z))
    (y : J₁ × Complement i → (Y ⟶ E)) [∀ l, IsMonHom (y l)]
    (part : IsLimit (Fan.mk (f := fun _ : J₁ × Complement i => E) Y y)),
    let u := labels c y part
    let U := labels c z prod
    ∀ (p : P ⟶ Z) [IsMonHom p]
    (full₀ : ∀ x, U (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x)))
    (quot : translationQuotient p U (powerData₀).subgroup)
    (positive : i ≠ .inl 0)
    (maps : TateQuotient.FactorMaps i u U V₀ (proj₀))
    (D₀ : ComplementIndex (I := J₁) i Y)
    (entries : ∀ b, TateQuotient.polarMatrix O D₀.system w (axis y part) b
      (D₀.ρ (D₀.data.polar b))),
    let natural := ComplementIndex.coordinates (A := A) (C := pic) system D₀ U p maps.inc
      y part polar full₀ maps.pos entries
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
    ∀ {Y₁ : Over (Spec (CommRingCat.of k))} [GrpObj Y₁] [IsProper Y₁.hom]
      [AlgebraicGeometry.IsIntegral Y₁.left]
      (l : J₁ → (Y₁ ⟶ E)) [∀ j, IsMonHom (l j)]
      (sel : IsLimit (Fan.mk (f := fun _ : J₁ => E) Y₁ l))
      (_V₂ : EllipticIndex O w (axis l sel) (equalizer geo.r (1 : geo.Z ⟶ maps.part)))
      (V₁ : EllipticIndex O w (fun j : J₁ × (Fin 3 ⊕ Fin m) => axis z prod j.swap) Z),
    let _ : IsProper geo.P.hom := inferInstanceAs (IsProper P.hom)
    let _ : AlgebraicGeometry.IsIntegral geo.P.left := inferInstanceAs (AlgebraicGeometry.IsIntegral P.left)
    let allIndex := QuotientGeometry.fullIndex (pMon := zm) geo system rfl polar z prod rfl V₁
    ∃ firstIndex : QuotientGeometry.SelectedRepresented geo,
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
    let relative := @CechData.relative_of_dual k P₀ X₀ X₁ _ _ _ _
      geo.Z Zdual _ _ geo.V₀ labelDual geo.downstairs embed products pic.inv
      (fun a => A.ev (pic.hom a)) reps onto _ _ _ (pic.bundle (s₀).f)
      (degrees.associated _) (degrees.hom _) (degrees.action _) inclusion fullData
    let h := fullData.kernel_of_relative coord relative
    ∀ (_separates : fullData.detectsFirstOrder coord h),
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H)



include polar in
theorem indexActionCase_of_factors (T : PicardProducts E)
    (charts : TateQuotient.curveCharts c R.rep O.base)
    (proof : factorActionCase (i := i) sig dim ha hb b w basis q A pic curve system V₀ embed
      products f real reps) :
    indexActionCase (i := i) sig dim ha hb b w basis q A pic curve system V₀ embed
      products f real reps polar := by
  intro Y P _ _ _ _ _ _ Λ A₀ _ _ _ 𝒜 _ eZ _ z zm prod y _ part u U p _ full₀ quot positive maps
    D₀ entries natural commY commZ M source geo integral onto L
  obtain ⟨T₂,cover,step⟩ := proof (𝒜 := 𝒜) eZ u U p full₀ quot positive maps D₀ natural
  refine ⟨T₂,cover,?_⟩
  intro Y₁ _ _ _ l _ sel V₂ V₁ properP integralP allIndex
  obtain ⟨firstIndex⟩ := QuotientGeometry.selectedIndex (pMon := zm) geo system rfl polar z prod rfl l sel V₂
  obtain ⟨factors⟩ := QuotientGeometry.fullIndex_factors (pMon := zm) geo system rfl polar z prod rfl V₁ T charts
  refine ⟨firstIndex,?_⟩
  intro values pullData selected pp pi full firstData powerData Zdual _ _ labelDual degrees inclusion levels aff
  obtain ⟨agree,finish⟩ := step firstIndex allIndex labelDual degrees inclusion
  exact ⟨agree,finish factors⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic

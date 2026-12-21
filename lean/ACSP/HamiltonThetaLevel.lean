import ACSP.CechThetaDuality
import ACSP.HamiltonDegreeAction

/-! # Applying theta duality to the initial bundle and choosing the level -/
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
set_option maxHeartbeats 4000000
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

omit [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left] in
include polar in
theorem degreeActionCase.conclusion
    (h : degreeActionCase (i := i) sig dim ha hb b w basis q A pic curve system V₀ embed
      products f real reps polar)
    (duality : thetaDuality k)
    {Y P : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj P]
    [IsProper Y.hom] [IsReduced Y.left] [IsProper P.hom] [AlgebraicGeometry.IsIntegral P.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (eZ : Z.left ⟶ Proj 𝒜) [IsClosedImmersion eZ]
    (z : ((Fin 3 ⊕ Fin m) × J₁) → (P ⟶ E)) [∀ j, IsMonHom (z j)]
    (prod : IsLimit (Fan.mk (f := fun _ : ((Fin 3 ⊕ Fin m) × J₁) => E) P z))
    (y : J₁ × Complement i → (Y ⟶ E)) [∀ l, IsMonHom (y l)]
    (part : IsLimit (Fan.mk (f := fun _ : J₁ × Complement i => E) Y y))
    (p : P ⟶ Z) [IsMonHom p]
    (full₀ : ∀ x, (labels c z prod) (.ofAdd x) ≫ p = V₀ (.ofAdd (q.φ x)))
    (quot : translationQuotient p (labels c z prod) q.φ.ker)
    (positive : i ≠ .inl 0)
    (maps : TateQuotient.FactorMaps i (labels c y part) (labels c z prod) V₀ (proj₀))
    (D₀ : ComplementIndex (I := J₁) i Y)
    (entries : ∀ b, TateQuotient.polarMatrix O D₀.system w (axis y part) b
      (D₀.ρ (D₀.data.polar b)))
    {Y₁ : Over (Spec (CommRingCat.of k))} [GrpObj Y₁] [IsProper Y₁.hom]
      [AlgebraicGeometry.IsIntegral Y₁.left]
      (l : J₁ → (Y₁ ⟶ E)) [∀ j, IsMonHom (l j)]
      (sel : IsLimit (Fan.mk (f := fun _ : J₁ => E) Y₁ l))
      (_V₂ : EllipticIndex O w (axis l sel) (equalizer maps.r (1 : Z ⟶ maps.part)))
      (V₁ : EllipticIndex O w (fun j : J₁ × (Fin 3 ⊕ Fin m) => axis z prod j.swap) Z)
    {Zdual : Over (Spec (CommRingCat.of k))} [GrpObj Zdual] [IsProper Zdual.hom]
    (labelDual : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Zdual))
    [IsReduced Zdual.left] {B₁ B₂ : Type} [AddCommGroup B₁] [AddCommGroup B₂]
    (_Q : PicardSystem Zdual.left B₁) (_N : PicardSystem (E ⨯ Zdual).left B₂)
    (_dual : closedDual labelDual embed products system.rep)
    (_laws : PowerDegrees z prod (Equiv.prodComm _ _) V₁ system embed labelDual) :
    ∃ n : ℕ,
    let lev := orderLevel ha hb b (Signature.diagonal sig m) (q.integralRing w) (q.full w) n
    IdealConclusion lev i ρ k ∧ InEveryLattice lev i ρ k ∧ Principal.ActionInfinite (definingAction H) := by
  have hquot : translationQuotient p (labels c z prod) (powerData₀).subgroup :=
    q.ker ▸ quot
  obtain ⟨T₂,cover,step⟩ := h (𝒜 := 𝒜) eZ z prod y part p full₀ hquot positive maps D₀ entries
  obtain ⟨firstIndex,next⟩ := step l sel _V₂ V₁
  obtain ⟨agree,last⟩ := next labelDual _Q _N _dual _laws
  obtain ⟨α,action,coord,hom,loc,hker,finish⟩ := last
  let _ := SquareZero.comm_of_points V₀
  let _ : IsMonHom (show Z ⟶ Zdual from α) := hom
  let _ : IsLocalRing coord.R := loc
  have ker := @closedDual.stabilizer k P₀ X₀ X₁ _ _ _ _
    Z Zdual _ _ V₀ labelDual system.rep embed products pic.inv
    (fun a => A.ev (pic.hom a)) reps system.onto _ _ _ _dual (pic.bundle (s₀).f)
    α hom action
  refine ⟨FiniteKernel.exponent k coord.R,finish ?_⟩
  exact CechData.detects_of_duality (X := Z) (L := system.rep (pic.bundle (s₀).f))
    («φ» := α) _ coord duality ker hker

end
end HamiltonSplit
end
end ACSP.Arithmetic

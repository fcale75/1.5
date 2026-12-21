import ACSP.HamiltonFullGeneration
import ACSP.CurveWeilPullback
import ACSP.FourthPowerSections
import ACSP.ThetaTangent
import ACSP.QuaternaryEverywhere
import ACSP.HamiltonOrderTheorem
import ACSP.HamiltonBundlePairing
import ACSP.HamiltonSchemeSections
import ACSP.ThetaDimensionOne

/-!
# Theorem A from an arbitrary integral multiple of the trace form

The data on the original power concern the dual Weil pairing. The
geometric commutator formula only involves evaluation on the dual.
The common exponent at two is chosen from the finite coordinate ring.
-/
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

variable {U Y X M W : Type} [AddCommGroup U] [Module k U] [AddCommGroup Y] [Module k Y]
    [AddCommGroup X] [AddCommGroup M] [Module k M] [AddCommGroup W] [Module k W]
    {V : Inversion.Cover k} {Q : V.Square} {v : OddPlace F} {D₁ : Sections (k := k) v X Y U}
    {E' : Evaluation k M W} {t : M →ₗ[k] M}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
omit [CharZero D] in
include ha hb in
theorem hamilton_positive_norm (σ : F →+* ℝ) : B.NormTheorem :=
  PositiveNorms.model (B := B) (QuadraticForms.reduced_norm F)
    (fun τ => by rw [ha,hb,map_neg,map_one]; constructor <;> norm_num) σ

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
    (r : PrimeTate.Representative (Signature.diagonal sig m) b ha hb
      (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)
      A q (polarization b (sig.diagonal m)))
    (pic : Picard (q.integralRing w) P₀ A.matrix)
local instance matrix_torsionFree : IsAddTorsionFree
    (Matrix ((Fin 3 ⊕ Fin m) × J₁) ((Fin 3 ⊕ Fin m) × J₁) Rational) :=
  .of_module_rat _

section
local notation "s₀" => PrimeTate.Representative.integral r
local notation "C₀" => Picard.square pic (PrimeTate.Integral.f (s₀))
local notation "e₀" => (PrimeTate.Integral.e (s₀) + 2)
local notation "pol" => PrimeTate.Integral.polar (s₀) pic
local notation "φ" => Picard.hom pic (Picard.bundle pic (PrimeTate.Integral.f (s₀)))

set_option maxHeartbeats 3000000 in
theorem hamilton_poincare [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (perfect : Y₀.Perfect)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (series : LinearSeries k Y U (q.factorPoint ha hb b (factors).power i v))
    (G : let points := (q.points (factors).power same)
         let tests := points.tests (q.coordinates T₁ same) (q.full w)
         let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
         let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
         ExternalProduct
           ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
             (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
               ((s₀).weil pic same comm)) (points.geometry P geo)).action
             (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
           (series.sections (q.factorPoint_zero ha hb b (factors).power i v)) Q E' t (T₁.level 1).space) :
    HamiltonAt S₁ i v ρ k := by
  let points := (q.points (factors).power same)
  let tests := points.tests (q.coordinates T₁ same) (q.full w)
  let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
  let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
  have zero (x) : ι x = 0 := (s₀).bundle_kernel pic _ (kernel x)
  have only : Subsingleton (R →ₐ[k] k) :=
    ⟨fun x y => ι.injective ((zero x).trans (zero y).symm)⟩
  have killed (x) : (2^c : ℕ) • ι x = 0 := by rw [zero x,smul_zero]
  have dim₁ := J₀.sections.dimension J₀.basis q.isogeny ι zero perfect
    (show KernelDegree ι 1 _ from (rr 1).2)
  have ranks := rr.ranks b q c killed J₀.basis dim₁
  exact hamilton_order sig hnorm dim ha hb b (q.full w)
    (generated_hamilton sig (hnorm) dim ha hb) q same
    points (q.projection ha hb b (factors).power i) P ((s₀).weil pic same comm) geo
    ranks ι killed perfect (J₀.order ha hb b only dim₁) G

end

variable (curve : PrimeTate.CurvePullback (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) A q)

local notation "s₀" => PrimeTate.Representative.integral (PrimeTate.CoordinateDuality.representative (PrimeTate.CurvePullback.coordinates curve))
local notation "C₀" => Picard.square pic (PrimeTate.Integral.f (s₀))
local notation "e₀" => (PrimeTate.Integral.e (s₀) + 2)
local notation "pol" => PrimeTate.Integral.polar (s₀) pic
local notation "φ" => Picard.hom pic (Picard.bundle pic (PrimeTate.Integral.f (s₀)))

set_option maxHeartbeats 3000000 in
/-- The trace homomorphism is constructed from the pullbacks of the
principal polarization along the coordinate maps back to the curve. -/
theorem hamilton_from_curve [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (perfect : Y₀.Perfect)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (series : LinearSeries k Y U (q.factorPoint ha hb b (factors).power i v))
    (G : let points := (q.points (factors).power same)
         let tests := points.tests (q.coordinates T₁ same) (q.full w)
         let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
         let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
         ExternalProduct
           ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
             (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
               ((s₀).weil pic same comm)) (points.geometry P geo)).action
             (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
           (series.sections (q.factorPoint_zero ha hb b (factors).power i v)) Q E' t (T₁.level 1).space) :
    HamiltonAt S₁ i v ρ k := by
  exact hamilton_poincare sig dim ha hb b w basis q A curve.coordinates.representative pic
    same L₀ comm ι kernel rr perfect J₀ series G

set_option maxHeartbeats 3000000 in
/-- For point separation on the first factor use products of translated
sections and the pullback of O(1) along the map of the square root.
Test the commutator against tangent vectors in one variable. -/
theorem hamilton_fourth_power [IsTotallyReal F]
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          SchemeSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    {W₁ : Type} [AddCommGroup W₁] [Module k W₁]
    (sections : FourthPower k W₁ Y P₀ ((A.ev φ).comp
      (q.action w (q.projector ha hb b (factors).power i)).range.subtype))
    (inc : Y →ₗ[k] U) (zero : U →ₗ[k] k) (shift : FieldAt v → U ≃ₗ[k] U)
    (fiber : ∀ t, ∃ μ : kˣ, ∀ y, zero (shift t (inc y)) =
      μ.val * sections.evalM (q.factorPoint ha hb b (factors).power i v t) y)
    (G : let series := sections.series
           (fun x hx => Subtype.ext ((s₀).bundle_kernel pic x.val hx))
           (q.factorPoint ha hb b (factors).power i v) inc zero shift fiber
         let points := (q.points (factors).power same)
         let tests := points.tests (q.coordinates T₁ same) (q.full w)
         let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
         let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
         ExternalProduct
           ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
             (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
               ((s₀).weil pic same comm)) (points.geometry P geo)).action
             (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
           (series.sections (q.factorPoint_zero ha hb b (factors).power i v)) Q E' t (T₁.level 1).space) :
    HamiltonAt S₁ i v ρ k := by
  have only : Subsingleton (R →ₐ[k] k) :=
    ⟨fun x y => ι.injective (((s₀).bundle_kernel pic _ (kernel x)).trans
        ((s₀).bundle_kernel pic _ (kernel y)).symm)⟩
  have perfect := Y₀.perfect_of_tangent only test
  let series := sections.series
    (fun x hx => Subtype.ext ((s₀).bundle_kernel pic x.val hx))
    (q.factorPoint ha hb b (factors).power i v) inc zero shift fiber
  exact hamilton_from_curve sig dim ha hb b w basis q A pic curve
    same L₀ comm ι kernel rr perfect J₀ series G

end

end HamiltonSplit
end
end ACSP.Arithmetic

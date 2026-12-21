import ACSP.HamiltonOrdinaryProducts
import ACSP.HamiltonTensorActions

/-! # Theorem A from a geometric first factor

The external tensor product supplies the multiplication maps, and
the actions on ordinary cohomology follow from their restrictions.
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


variable {k : Type} [Field k] {i : Fin 3 ⊕ Fin m}

variable {R T K U₀ L' J : Type} [CommRing R] [Algebra k R] [Group T] [Group K] [Group U₀] [Group L']
    [Fintype J] [DecidableEq J] [Nonempty J]
    {C : ThetaExtension R T K}
    {C' : ThetaExtension (R ⊗[k] R) U₀ L'}
    {T' K' : Type} [Group T'] [Group K'] {C'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) T' K'}
    {Y₀ : ThetaBaseChange C C' C''} [FiniteDimensional k R]

variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}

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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair ProjectivePair.Cech
open ProjectivePair.Cech.OddCohomology
attribute [local instance] QuotientGeometry.zg QuotientGeometry.zp QuotientGeometry.jm QuotientGeometry.rm
set_option maxHeartbeats 24000000
set_option Elab.async false

theorem hamilton_tensor_products [IsTotallyReal F]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X.left ⟶ Proj 𝒜) [IsClosedImmersion j]
    (L M : X.left.Modules)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L) [IsIso α]
    (geo : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i (factors).power s₀ pic X M)

    [IsCommMonObj geo.Z] [AlgebraicGeometry.IsIntegral geo.Z.left]
    (fullData : CechData geo.Z (geo.downstairs (pic.bundle (s₀).f)))
    (f : q.integralRing w → (geo.Z ⟶ geo.Z))
    (real : ∀ u, OddCohomology.realizes geo.V₀ (q.action w) u (f u))
    (values : PicardValues (X := geo.Z) (geo.downstairs (pic.bundle (s₀).f)) P₀)
    (agree : ∀ u, values.value (f u) = (C₀).pull u ((C₀).L + (C₀).L))
    (embed : X₁ →+ P₀) (inj : Function.Injective embed) :
    let model : PicardModel (X := geo.Z) C₀ (q.action w) (geo.downstairs (pic.bundle (s₀).f)) := ⟨geo.V₀,f,real,values,agree⟩
    let T₁ := fullData.levels q model
    let hsame : T₁.q = q.component := rfl
    let L₀ := fullData.pulls q model
    ∀ (_comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (_kernel : ∀ x, A.ev φ (ι x) = 0)
    (_rr : fullData.degrees ι) (_test : Y₀.TangentTest)
    (_J₀ : let tests := ((q.points (factors).power hsame).tests (q.coordinates T₁ hsame) (q.full w))
          FactorThetaSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (D₁ : LocalFunctions.FirstBundle k
      (q.action w (q.projector ha hb b (factors).power i)).range)
    (_polarTest : ∀ x, D₁.functions.Same (LocalFunctions.move D₁.M x) D₁.M →
      A.ev φ x.val = 0)
    (_classes : model.respectsIso)
    (_levels : ∀ l, affineAcyclic (OddCohomology.bundle M l))
    (_first : FirstFactor geo.V₀ (q.action w (q.projector ha hb b (factors).power i)).range.subtype
      geo.r (geo.downstairs (pic.bundle (s₀).f)) M D₁),
    Conclusion S₁ i ρ k := by
  intro model T₁ hsame L₀ comm ι kernel rr test J₀ D₁ polarTest classes levels factor
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have := separated j
  let slices := geo.slices f real values agree classes T₂ (affine_initial levels) levels
  let points := q.points (factors).power hsame
  let tests := points.tests (q.coordinates T₁ hsame) (q.full w)
  let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
  let data := T₂.inversion α j (inverseMap_twice X) (identityPoint_over X)
    (identityPoint_fixed X) (inverseMap_over X)
  let r : P.action.Δ := ⟨B.pointAt (sig.diagonal m) i,
    point_domain ha hb b _ i (q.projection ha hb b (factors).power i)⟩
  let u := q.reflectFirst ha hb b (factors).power i
  let t := q.action w (q.projector ha hb b (factors).power i)
  have act (z : X₀) : geo.V₀ (.ofAdd z) ≫ f u = geo.V₀ (.ofAdd (z - (t z + t z))) := by
    rw [real,show q.action w u z = _ from q.reflect_action ha hb b (factors).power i z]
  refine hamilton_ordinary_products (Y₀ := Y₀) (i := i) sig dim ha hb b w basis q A pic curve
    j L M T₂ α geo fullData f real values agree embed inj comm ι kernel rr test J₀ D₁
    polarTest classes levels ?_
  exact fullData.tensor_actions q model ha hb b tests e₀ pol t data.D rfl slices
    (split := geo.split) (kill := geo.kill_first) data.chart.toBasisAtZero data.atOrigin factor
    geo.proj (q.projector_square ha hb b (factors).power i) i r rfl u
    (q.reflect_matrix ha hb b (factors).power i) act

end
end HamiltonSplit
end
end ACSP.Arithmetic

import ACSP.ComplementPullback
import ACSP.HamiltonSeesaw
import ACSP.FactorThetaSections
import ACSP.FirstFactorInversion

/-! # Theorem A by descent from the elliptic power on the complementary factor -/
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

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectivePair.Cech in
set_option maxHeartbeats 6000000 in
theorem hamilton_factor_inversion [IsTotallyReal F]
    (embed : X₁ →+ P₀) (inj : Function.Injective embed)
    (same : T₁.q = q.component)
    (L₀ : (C₀).Functorial T₁ E (q.points (factors).power same).ev)
    (comm : A.ThetaPairing T₁ φ)
    (ι : (R →ₐ[k] k) ↪ X₀) (kernel : ∀ x, A.ev φ (ι x) = 0)
    (rr : T₁.RiemannRoch ι) (test : Y₀.TangentTest)
    (J₀ : let tests := ((q.points (factors).power same).tests (q.coordinates T₁ same) (q.full w))
          FactorThetaSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J)
    (D₁ : LocalFunctions.FirstBundle k
      (q.action w (q.projector ha hb b (factors).power i)).range)
    {X : Scheme.{0}} [CompactSpace X] [AlgebraicGeometry.IsIntegral X]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X ⟶ Proj 𝒜) [IsClosedImmersion j]
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [UniversallyClosed p]
    {s : X ⟶ X} (inv : s ≫ s = 𝟙 X)
    (z₀ : Spec (CommRingCat.of k) ⟶ X) (rat : z₀ ≫ p = 𝟙 _) (fix : z₀ ≫ s = z₀)
    (pt : (Spec (CommRingCat.of k) ⟶ X) → X₀)
    (zero : ∀ x, x ≫ p = 𝟙 _ → pt x = 0 → origin z₀ ∈ Set.range x)
    (neg : ∀ x, x ≫ p = 𝟙 _ → pt (x ≫ s) = -pt x)
    (L M : X.Modules) (over : s ≫ p = p)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward s).obj L) [IsIso α]
    {U W : Type} [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]
    (E' : Evaluation k U W) (t : U →ₗ[k] U)
    (products :
      letI := separated j
      let points := q.points (factors).power same
      let tests := points.tests (q.coordinates T₁ same) (q.full w)
      let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
      let data := T₂.inversion α j inv rat fix over
      ∃ quotient : ComplementPullback p M data.D sig b i,
      let van := quotient.index
      let Q := (ProjectivePair.Cech.frame (data.chart.frame data.lin) van).square
        (ProjectivePair.only_origin q.isogeny pt zero neg)
      ∀ r : P.action.Δ, r.val = B.pointAt (sig.diagonal m) i →
        ∃ G : FactorRestriction (A := P.action) r Q E' t T₁ D₁.Y,
          G.FirstInversion (r⁻¹ * FactorThetaSections.minus ha hb b (P := P)) ∧
          ∀ j : OddIndex, j.n.Prime →
            Nonempty (BundleProducts D₁ G
              (q.action w (q.projector ha hb b (factors).power i)).range.subtype j)) :
    Conclusion S₁ i ρ k := by
  have := separated j
  obtain ⟨quotient,prod⟩ := products
  let points := q.points (factors).power same
  let tests := points.tests (q.coordinates T₁ same) (q.full w)
  let P := SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀
  let geo := SquareClass.geometry ha hb b tests C₀ e₀ pol points L₀
  let op :=
    ((orderTate ha hb b tests sm₁ i (q.projection ha hb b (factors).power i) P
      (pair_orderLevel ha hb b (sig.diagonal m) (q.integralRing w) (q.full w) c
        ((s₀).weil pic same comm)) (points.geometry P geo)).action
      (form_dense (m := m) sig hnorm) J₀.basis).isogenies.operators
  obtain ⟨G,first,layers⟩ := prod op.pointAt rfl
  have laws := first.laws (i := i) rfl rfl layers
  let inc := (q.action w (q.projector ha hb b (factors).power i)).range.subtype
  have stab := BundleProducts.trivial layers (fun _ _ h => Subtype.ext h)
  have faithful : ∀ x, ((A.ev φ).comp inc) x = 0 → x = 0 :=
    fun x hx => Subtype.ext ((s₀).bundle_kernel pic x.val hx)
  let δ := embed.comp ((A.ev (pic.hom (pic.poincare (s₀).f))).comp inc)
  have four : ∀ x, embed (((A.ev φ).comp inc) x) = (4 : ℕ) • δ x := by
    intro x
    change embed (A.ev (pic.hom (pic.bundle (s₀).f)) (inc x)) = _
    rw [pic.fourth,map_nsmul,map_nsmul,AddMonoidHom.smul_apply,map_nsmul]
    rfl
  let root := D₁.toRoot stab faithful embed inj δ four
  obtain ⟨J'⟩ := FactorThetaSections.with_factor ha hb b J₀ laws layers (root.free 0)
  apply hamilton_seesaw sig dim ha hb b w basis q A pic curve embed inj same L₀
    comm ι kernel rr test J' D₁ j p inv z₀ rat fix pt zero neg L M over T₂ α E' t
  refine ⟨quotient.index,?_⟩
  intro Q r hr
  obtain ⟨G',_,layers'⟩ := prod r hr
  exact ⟨G',layers'⟩

end
end HamiltonSplit
end
end ACSP.Arithmetic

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

variable {Y : Type} [AddCommGroup Y] [Module k Y]
    {V : Inversion.Cover k} {v : OddPlace F}

variable [CharP k 2] [IsAlgClosed k]


open Hermitian.QuaternionModel.Hamilton Inversion.Integrality
variable {J₁ : Type} [Fintype J₁] [DecidableEq J₁]
    (ha : B.a = -1) (hb : B.b = -1) (b : Basis J₁ ℚ F)
section
open scoped Classical
variable [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {X₀ : Type} [AddCommGroup X₀] {T₁ : TateLevels F (Fin 3 ⊕ Fin m) k Z X₀}
    (w : HamiltonCurve.Omega k)
    (basis : OddPlace.IntegerBasis b)
    (q : TateQuotient ((PrimeTate.transport ha hb (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k)).power
      (Signature.diagonal sig m)) X₀)

local notation "dual" => TateQuotient.dualMaps q w
local notation "curve" => PrimeTate.pointDuality (w := w) (X := X₀) (k := k) (I := Fin 3 ⊕ Fin m) (B := B) (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q
local notation "P₁" => PoincareImage.Classes (q.adjoint w) q.Dual

set_option linter.defProp false in
set_option maxHeartbeats 1500000 in
def hamilton_factor_inversion_points [IsTotallyReal F] :=
  let pic := PrimeTate.pointPicard (sig.diagonal m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q
  let result : PrimeTate.CurvePullback (sig.diagonal m) b ha hb (HamiltonCurve.DivisionBasis.all_primes w)
      basis (HamiltonCurve.torsion_bound k) (dual) q := (curve)
  let step := hamilton_factor_inversion (Y₀ := Y₀) (T₁ := T₁) (E := E) (i := i) (J := J)
    (P₀ := P₁) (X₁ := q.Dual) (H₀ := q.HomDual w)
    sig dim ha hb b w basis q (dual)
  step pic result (PoincareImage.twist (q.adjoint w)) (PoincareImage.twist_injective (q.adjoint w))

end
end HamiltonSplit
end
end ACSP.Arithmetic

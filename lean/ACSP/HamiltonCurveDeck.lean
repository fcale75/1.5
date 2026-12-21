import ACSP.HamiltonWeilValue
import ACSP.DualPointTrace
import ACSP.DeckDualEvaluation

/-! # Theorem A with the character comparison restricted to the elliptic curve -/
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
open scoped CategoryTheory.MonObj
attribute [local instance] QuotientGeometry.zg QuotientGeometry.zp QuotientGeometry.jm QuotientGeometry.rm
attribute [local instance] QuotientGeometry.FullPower.ringR QuotientGeometry.FullPower.groupPic
set_option maxHeartbeats 24000000
set_option Elab.async false

variable [IsTotallyReal F]

/-- The remaining geometric hypotheses and conclusion, parametrized by a
labelling of dual points. Keeping the dual abstract here avoids expanding
the quotient defining its points in each of the Picard hypotheses. -/
def curveCase (labelPts : q.Dual ≃+ X₁) : Prop :=
  ∀
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
    {Λ A₀ : Type} [CommRing A₀] [SetLike Λ A₀] [AddSubgroupClass Λ A₀]
    {𝒜 : ℕ → Λ} [GradedRing 𝒜] (j : X.left ⟶ Proj 𝒜) [IsClosedImmersion j]
    (L M : X.left.Modules)
    (T₂ : TensorSquare L M)
    (α : L ⟶ (Scheme.Modules.pushforward (inverseMap X)).obj L) [IsIso α]
    (geo : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i (factors).power s₀ pic X M)

    [IsCommMonObj geo.Z] [AlgebraicGeometry.IsIntegral geo.Z.left]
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
    let polarMap := degrees.associated (pic.bundle (s₀).f)
    ∀ (_comp : TateQuotient.CurveComparison q geo.V₀ (fun β => geo.downstairs (embed (labelPts β))))
    (_original : TwoLines.FiniteKernel.base k R ≅ equalizer polarMap (1 : geo.Z ⟶ Zdual))
    (_test : Y₀.TangentTest)
    (_J₀ : let tests := ((q.points (factors).power hsame).tests (q.coordinates T₁ hsame) (q.full w))
          FactorThetaSections ha hb b tests sm₁
            (SquareClass.evaluation ha hb b tests C₀ e₀ pol L₀) Y₀ J),
    Conclusion S₁ i ρ k

theorem curveCase_of_tests (labelPts : q.Dual ≃+ X₁)
    (tests : ∀ v z β, A.test v z (labelPts β) = q.test v z β) :
    curveCase (Y₀ := Y₀) (J := J) (i := i) sig dim ha hb b w basis q A pic curve labelPts := by
  intro X _ _ _ Λ A₀ _ _ _ 𝒜 _ j _ L M T₂ α _ geo _ _ f real values agree embed inj levels
    reps pullData firstData powerData Zdual _ _ labelDual degrees cover dimension aff
    fullData model T₁ hsame L₀ polarMap comparison original test J₀
  have : Nonempty J₁ := by
    cases isEmpty_or_nonempty J₁ with
    | inl h =>
      have eq := b.sum_repr (1 : F)
      rw [Fintype.sum_empty] at eq
      exact (zero_ne_one eq).elim
    | inr h => exact h
  have canonical := TateQuotient.weil_of_curve (A := geo.Z) q geo.V₀ w
    (embed.comp labelPts.toAddMonoidHom) reps comparison
  have weil : A.weilValue (X := geo.Z) q (fun β => geo.downstairs (embed β)) geo.V₀ := by
    intro l v t ht y hy e β hβ a₀ val
    obtain ⟨γ,rfl⟩ := labelPts.surjective β
    rw [tests]
    have kill : l.n • γ = 0 := labelPts.injective (by rw [map_nsmul,hβ,map_zero])
    exact canonical l v t ht y hy e γ kill a₀ val
  exact hamilton_weil_value (Y₀ := Y₀) (i := i) sig dim ha hb b w basis q A pic curve
    j L M T₂ α geo f real values agree embed inj levels reps pullData firstData powerData
    labelDual degrees cover dimension aff weil original test J₀

local notation "D₁" => TateQuotient.dualMaps q w
local notation "d₁" => PrimeTate.pointDuality (Signature.diagonal sig m) b ha hb
    (HamiltonCurve.DivisionBasis.all_primes w) basis (HamiltonCurve.torsion_bound k) q

theorem hamilton_curve_deck (classes : Picard (q.integralRing w) P₀ (D₁).matrix) :
    curveCase (Y₀ := Y₀) (J := J) (i := i) sig dim ha hb b w basis q D₁ classes d₁
      (AddEquiv.refl _) :=
  curveCase_of_tests (Y₀ := Y₀) (J := J) (i := i) sig dim ha hb b w basis q D₁ classes d₁
    (AddEquiv.refl _) (fun _ _ _ => rfl)

end
end HamiltonSplit
end
end ACSP.Arithmetic

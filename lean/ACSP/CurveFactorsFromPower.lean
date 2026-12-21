import ACSP.FullCurveFactors
import ACSP.QuotientPicardFunctors
import ACSP.EffectiveCurveOrigin

/-! # The curve data in the duality computation from a product polarization -/
namespace ACSP.Inversion.ProjectivePair.Cech
open scoped Classical
open AlgebraicGeometry CategoryTheory NumberField Module MonObj
open Hermitian Hermitian.QuaternionModel
noncomputable section
open LocalFrameMap Index Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
open ACSP.Inversion.Integrality
open ACSP.Arithmetic.HamiltonSplit

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
variable {F I B V : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Fintype I] [DecidableEq I] [DivisionRing B] [StarRing B] [Algebra F B]
    [AddCommGroup V] [Module B V] {H : Form B V} {σ : F →+* ℝ} {e : V} {a : F}
    {m : ℕ}

variable {X₀ X₁ P₀ H₀ : Type}
    [AddCommGroup X₀] [AddCommGroup X₁] [AddCommGroup P₀] [AddCommGroup H₀]
    {W : TatePower F (Fin 3 ⊕ Fin m) k ((Fin 3 ⊕ Fin m) × I)}
    {q : TateQuotient W X₀}
    [CharZero B] [Algebra (ZMod 2) k] [Algebra.IsAlgebraic (ZMod 2) k]
    {B₀ : QuaternionModel F B} {ha : B₀.a = -1} {hb : B₀.b = -1}
    {w : HamiltonCurve.Omega k} {sig : Signature H σ e a}
    {S : Choices B₀ (sig.diagonal m)} {b : Basis I ℚ F} {i : Fin 3 ⊕ Fin m}
    {A : DualMaps F (Fin 3 ⊕ Fin m) k X₀ X₁ H₀
      (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
    {O : Subring (Matrix ((Fin 3 ⊕ Fin m) × I) ((Fin 3 ⊕ Fin m) × I) Rational)}
namespace QuotientGeometry

attribute [local instance] yg pg zg yp zp yr yc pm im bm jm rm ringR groupPic

variable {h : PowerTate W w S (Hamilton.action b ha hb (sig.diagonal m))}
    {s₀ : PrimeTate.Integral A q (polarization b (sig.diagonal m))}
    {C : Picard (q.integralRing w) P₀ A.matrix} {M : X.left.Modules}
    (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M)

open OddCohomology
set_option maxHeartbeats 2500000




attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G)
open HamiltonCurve Matrix


attribute [local instance] FullRepresented.ringR FullRepresented.groupPic
  PicardProducts.c PicardProducts.a
open TateQuotient
variable [IsProper G.P.hom] [AlgebraicGeometry.IsIntegral G.P.left]
    (V₁ : FullRepresented G)
    {E : Over (Spec (CommRingCat.of k))} [GrpObj E] [IsProper E.hom]
    [AlgebraicGeometry.IsIntegral E.left]
    (v : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E))
    {R : Type} [AddCommGroup R] (S : PicardSystem E.left R) (T : PicardProducts E)
    (a₀ : R) (charts : curveCharts v S.rep a₀)
    (p : ((Fin 3 ⊕ Fin m) × I) → (G.P ⟶ E))
    (act : ∀ (x : ((Fin 3 ⊕ Fin m) × I) → Points k) j, G.U (.ofAdd x) ≫ p j = v (.ofAdd (x j)))
    (principal : ∀ j : (Fin 3 ⊕ Fin m) × I, V₁.data.polar (S.pullClass V₁.index.power (p j).left a₀) =
      V₁.incl (Matrix.single j.swap j.swap 1))
    (onto : ∀ L : G.Z.left.Modules, locallyFreeOne L → ∃ b, Nonempty (L ≅ G.downstairs b))

omit [IsTotallyReal F] in
include charts act principal onto T in
theorem FullRepresented.curve_factors :
    Nonempty (CurveFactors G ((V₁.cohomology G).toPower G)) := by
  have cube := T.universal.faces S T.double T.triple
  refine ⟨{
    E := E
    points := v
    Pic := R
    line := S.rep
    neg := S.pullClass S (inverseMap E)
    diff := S.difference T.double T.triple cube v
    reps := S.representatives T.double T.triple cube v
    base := a₀
    values := T.values S a₀
    pullbacks := fun f => ⟨S.comparison S f.left a₀⟩
    charts := charts
    projection := p
    coords := act
    pull := fun j => S.pullClass V₁.index.power (p j).left
    projClass := fun j t => ⟨S.comparison V₁.index.power (p j).left t⟩
    principal := principal
    faithful := V₁.index.power.faithful
    represent := ?_ }⟩
  intro r _
  apply onto
  intro x
  obtain ⟨U,h,t,fr⟩ := S.line a₀ (r.left x)
  exact ⟨r.left ⁻¹ᵁ U,h,_,inverseImage_frame r.left fr⟩

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

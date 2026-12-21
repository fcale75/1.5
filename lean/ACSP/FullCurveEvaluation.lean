import ACSP.FullCurveFactors

/-! # The elliptic curve formula and the matrices of the product projections -/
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
variable {F I B V : Type} [Field F] [NumberField F]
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
local notation "J₀" => (Fin 3 ⊕ Fin m) × I

attribute [local instance] CurveFactors.eg CurveFactors.ep CurveFactors.ei
    CurveFactors.groupPic
variable (D : CurveFactors G Q)

theorem CurveFactors.symmetric : D.neg D.base = D.base :=
  TateQuotient.curve_symmetric D.points D.line D.base D.reps D.charts

theorem CurveFactors.formula :
    TateQuotient.curveValues D.points (fun x => D.line (D.diff D.base x)) := by
  have := SquareZero.comm_of_points D.points
  obtain ⟨sections,ev⟩ := TateQuotient.sections_of_charts D.points D.line D.base D.reps D.charts
  exact TateQuotient.curveValues_of_coordinates D.points D.line D.base sections
    ev D.reps D.values D.pullbacks (CurveFactors.symmetric G Q D)

theorem CurveFactors.power (d : ℕ) :
    Nonempty ((Scheme.Modules.pullback ((𝟙 D.E)^d).left).obj (D.line D.base) ≅
      D.line (d^2 • D.base)) := by
  have := SquareZero.comm_of_points D.points
  have symm := D.reps.inverse D.base
  rw [CurveFactors.symmetric G Q D] at symm
  exact D.values.symmetric_pull D.reps.faithful D.pullbacks symm d

theorem CurveFactors.axis (j : J₀) :
    Q.ρ (Q.data.polar (D.pull j D.base)) = Matrix.single j.swap j.swap 1 := by
  rw [D.principal,Q.compat]
  apply Matrix.ext
  intro u v
  simp [Matrix.single_apply,apply_ite]

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

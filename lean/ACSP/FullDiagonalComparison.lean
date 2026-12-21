import ACSP.FullCoordinateComparison
import ACSP.DiagonalPolarPullback

/-! # The diagonal test for the Weil comparison -/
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

variable (labelPts : q.Dual ≃+ X₁)
    (entry : ((Fin 3 ⊕ Fin m) × I) → H₀)
    (mat : ∀ i, A.matrix (entry i) = q.isogeny.degree • Matrix.single i i 1)
    (ev : ∀ i x, labelPts (q.dualCoordinate i (q.isogeny.toPower x i)) = A.ev (entry i) x)
    (embed : X₁ →+ P₀)
    (reps : PicardRepresentatives G.V₀ G.downstairs C.inv
      (fun t => embed.comp (A.ev (C.hom t))))

include D mat ev reps in
theorem comparison_from_diagonal [AlgebraicGeometry.IsReduced G.Z.left]
    (selected : SelectedGeometry G) :
    q.CurveComparison G.V₀ (fun β => G.downstairs (embed (labelPts β))) := by
  have := selected.pp
  have := selected.pr
  have := SquareZero.comm_of_points G.U
  have := SquareZero.comm_of_points D.points
  have proj : ∀ j, IsMonHom (D.projection j) := fun j =>
    SquareZero.hom_of_labels G.U D.points (D.projection j) (Pi.evalAddMonoidHom _ j)
      (fun z => D.coords z j)
  have := (G.full_cover selected).2.1
  let axes := Equiv.prodComm I (Fin 3 ⊕ Fin m)
  let polar := Q.ρ.toAddMonoidHom.comp Q.data.polar
  let value := fun b => labelPts.symm.toAddMonoidHom.comp (A.ev (C.hom b))
  let inc := embed.comp labelPts.toAddMonoidHom
  have diag (b : P₀) (i : J₀)
      (eq : (A.matrix.comp C.hom) b = q.isogeny.degree • Matrix.single i i 1) (x : X₀) :
      value b x = q.dualCoordinate i (q.isogeny.toPower x i) := by
    have h : C.hom b = entry i := C.faithful (eq.trans (mat i).symm)
    change labelPts.symm (A.ev (C.hom b) x) = _
    rw [h,← ev,AddEquiv.symm_apply_apply]
  have tr : PicardRepresentatives G.V₀ G.downstairs C.inv
      (fun b => inc.comp (value b)) := by
    have he : (fun b => inc.comp (value b)) =
        (fun b => embed.comp (A.ev (C.hom b))) := by
      funext b
      apply AddMonoidHom.ext
      intro x
      exact congrArg embed (labelPts.apply_symm_apply _)
    rw [he]
    exact reps
  exact q.comparison_of_diagonal G.p G.U G.V₀ G.full G.quot D.points D.projection D.coords
    axes (A.matrix.comp C.hom) value diag Q.pull polar Q.natural inc tr Q.classes D.faithful D.reps D.base D.pull D.projClass
    (CurveFactors.axis G Q D) D.represent (CurveFactors.power G Q D _)
    (CurveFactors.formula G Q D)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech


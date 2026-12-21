import ACSP.FullQuotientEuler
import ACSP.HomOfPoints
import ACSP.DeckCurveSymmetry
import ACSP.CoordinatePolarPullback

/-! # The elliptic curve and projections of the original power -/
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
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] [IsProper X.hom] [IsReduced X.left]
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
local notation "J₀" => (Fin 3 ⊕ Fin m) × I

/-- The data use the degree-one bundle on the curve. The maps from the
quotient to the elliptic curve and their effect on dual points are derived. -/
structure CurveFactors (Q : FullPower G) where
  E : Over (Spec (CommRingCat.of k))
  [eg : GrpObj E]
  [ep : IsProper E.hom]
  [ei : AlgebraicGeometry.IsIntegral E.left]
  points : Multiplicative (Points k) ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ E)
  Pic : Type
  [groupPic : AddCommGroup Pic]
  line : Pic → E.left.Modules
  neg : Pic →+ Pic
  diff : Pic → (Points k →+ Pic)
  reps : PicardRepresentatives points line neg diff
  base : Pic
  values : PicardValues (X := E) (line base) Pic
  pullbacks : ∀ f : E ⟶ E, Nonempty ((Scheme.Modules.pullback f.left).obj (line base) ≅
    line (values.value f))
  charts : TateQuotient.curveCharts points line base
  projection : J₀ → (G.P ⟶ E)
  coords : ∀ (z : J₀ → Points k) j, G.U (.ofAdd z) ≫ projection j = points (.ofAdd (z j))
  pull : J₀ → (Pic →+ Q.Pic)
  projClass : ∀ j t, Nonempty ((Scheme.Modules.pullback (projection j).left).obj (line t)
    ≅ Q.bundles (pull j t))
  principal : ∀ j, Q.data.polar (pull j base) = Q.incl (Matrix.single j.swap j.swap 1)
  faithful : ∀ x y, Nonempty (Q.bundles x ≅ Q.bundles y) → x = y
  represent : ∀ r : G.Z ⟶ E, IsMonHom r →
    ∃ b, Nonempty ((Scheme.Modules.pullback r.left).obj (line base) ≅ G.downstairs b)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

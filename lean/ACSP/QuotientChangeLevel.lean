import ACSP.QuotientDualDegrees
import ACSP.FullCurveFactors

/-! # Changing the level leaves the geometric data unchanged -/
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
set_option maxHeartbeats 170000



attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G) {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))



variable {S' : Choices B₀ (sig.diagonal m)}
    (h' : PowerTate W w S' (Hamilton.action b ha hb (sig.diagonal m)))


omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem projector_at_level (u : q.integralRing w)
    (hu : u = q.projector ha hb b h i) (z : X₀) :
    G.V₀ (.ofAdd z) ≫ G.r ≫ G.j = G.V₀ (.ofAdd (z - q.action w u z)) := by
  subst u
  exact G.proj z

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] [IsAlgClosed k] in
theorem same_projector :
    q.projector ha hb b h' i = q.projector ha hb b h i :=
  Subtype.ext (Eq.refl (factorProjection I i))

/-- The matrix of the projector is independent of the chosen level.
Only its proof of integrality was indexed by this choice. -/
def changeLevel : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h' s₀ C X M :=
  { G with
    proj := G.projector_at_level (q.projector ha hb b h' i) (same_projector (h := h) h') }

def selectedAt (D : SelectedGeometry G) : SelectedGeometry (G.changeLevel h') :=
  { D with coordinates := D.coordinates }

def fullAt : FullPower (G.changeLevel h') :=
  { Q with classes := Q.classes }

def degreeAt (D : DualDegrees G Q v) :
    DualDegrees (G.changeLevel h') (G.fullAt Q h') v :=
  { D with associated := D.associated }

def curveAt (D : CurveFactors G Q) :
    CurveFactors (G.changeLevel h') (G.fullAt Q h') :=
  { D with projection := D.projection }

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

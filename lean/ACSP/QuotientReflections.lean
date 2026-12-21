import ACSP.QuotientKillFirst
import ACSP.OddPartialInversions

/-! # The two Hamilton reflections on the complementary factor -/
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

variable [IsReduced G.Z.left]
    (f : q.integralRing w → (G.Z ⟶ G.Z))
    (real : ∀ u, OddCohomology.realizes G.V₀ (q.action w) u (f u))

include real
omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem first_restriction :
    G.j.left ≫ (f (q.reflectFirst ha hb b h i)).left = G.j.left := by
  apply fixes_factor G.V₀ G.j G.r G.split _ (q.projector_square ha hb b h i) G.proj
  intro z
  rw [real,q.reflect_action ha hb b h i]

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] [IsTotallyReal F] in
theorem other_restriction :
    G.j.left ≫ (f (-(q.reflectFirst ha hb b h i))).left = inverseMap X ≫ G.j.left := by
  apply inverts_factor G.V₀ G.j G.r G.split _ (q.projector_square ha hb b h i) G.proj
  intro z
  rw [real,map_neg]
  change G.V₀ (.ofAdd (-(q.action w (q.reflectFirst ha hb b h i) z))) = _
  rw [q.reflect_action ha hb b h i,neg_sub]

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech


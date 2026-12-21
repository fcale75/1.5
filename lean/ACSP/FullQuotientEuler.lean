import ACSP.FullPowerIndex
import ACSP.CechEulerRank
import ACSP.QuotientCechVanishing

/-! # Riemann–Roch and index one for the full quotient -/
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



/-- The isogeny from the full elliptic power. The bases in the endomorphism
ring list the field basis index first. The rational quotient coordinates
list the Hermitian index first. -/
structure FullPower (G : QuotientGeometry (sig := sig) (ha := ha) (hb := hb) i h s₀ C X M) where
  R : Type
  Pic : Type
  [ringR : Ring R]
  [groupPic : AddCommGroup Pic]
  incl : Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) ℤ →+* R
  data : PowerRR incl Pic
  ρ : R →+* Matrix (I × (Fin 3 ⊕ Fin m)) (I × (Fin 3 ⊕ Fin m)) Rational
  inj : Function.Injective ρ
  compat : ∀ T, ρ (incl T) =
    (algebraMap ℚ Rational).mapMatrix ((Int.castRingHom ℚ).mapMatrix T)
  pull : P₀ →+ Pic
  natural : ∀ L, let g := factorColumns (Prod.swap (α := I) (β := Fin 3 ⊕ Fin m)) W.index
    ρ (data.polar (pull L)) = gᴴ * A.matrix (C.hom L) * g
  bundles : Pic → G.P.left.Modules
  classes : ∀ a, (Scheme.Modules.pullback G.p.left).obj (G.downstairs a) ≅ bundles (pull a)
  mumford : MumfordCover G.P G.Z data bundles

attribute [local instance] FullPower.ringR FullPower.groupPic
variable (Q : FullPower G) (D : SelectedGeometry G) [AlgebraicGeometry.IsReduced G.Z.left]

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
include D in
theorem full_euler (r : ℕ) (hr : 0 < r) (L : G.Z.left.Modules)
    (line : locallyFreeOne L) (iso : Nonempty (L ≅ G.downstairs (r • C.bundle s₀.f))) :
    Q.mumford.euler L ≠ 0 ∧ Q.mumford.euler L = -(Q.mumford.h L 1 : ℤ) := by
  obtain ⟨v⟩ := iso
  apply Q.mumford.euler_one G.p (G.full_cover D) L line (Q.pull (r • C.bundle s₀.f))
    ⟨(Scheme.Modules.pullback G.p.left).mapIso v ≪≫ Q.classes _⟩
  intro P eval
  exact PowerRR.full_index sig b s₀ C Q.data Q.ρ Q.inj Q.compat W.index Q.pull Q.natural
    W.bounds.choose_spec.odd.pos r hr eval

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

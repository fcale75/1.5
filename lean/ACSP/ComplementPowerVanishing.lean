import ACSP.QuotientGeometrySlices
import ACSP.OddFullVanishing
import ACSP.OddSymmetricPull

/-! # No sections of positive multiples on the complementary power -/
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


omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
theorem positive_multiple_zero (n : ℕ) (hn : 0 < n) (N : G.Y.left.Modules)
    (up : Nonempty (N ≅ G.upstairs (G.pull (n • C.bundle s₀.f)))) :
    Subsingleton Γ(N,⊤) := by
  obtain ⟨P,eval,van⟩ := G.mumford N _ up
  have rep := (PowerRR.bundle_representation sig b i s₀ C G.data G.ρ G.inj G.compat
    W.index G.pull G.natural).scale n
  rw [← map_nsmul,← map_nsmul,← traceBlocks_scale,smul_smul,traceBlocks_scale] at rep
  have pos : 0 < W.index := W.bounds.choose_spec.odd.pos
  have rr := G.data.twists rep eval
  obtain ⟨nz,deg⟩ := complement_index sig b i G.positive
    (fun _ => (n : ℝ) * ((W.index : ℝ)^2 * 2^(s₀.e+3))) (fun _ => by positivity) P rr
  let e₀ := pushforwardZero (𝟙 G.Y.left) N
  exact ⟨fun x y => e₀.injective ((van nz 0 (by rw [deg]; decide)).elim _ _)⟩

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

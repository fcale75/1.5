import ACSP.OddAffineInitial
import ACSP.ComplementOddVanishing
import ACSP.SelectedKernelSection
import ACSP.HamiltonCechData

/-! # The full Čech data with vanishing deduced from the complementary index -/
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

variable [IsCommMonObj G.Z] [AlgebraicGeometry.IsIntegral G.Z.left]
    (f : q.integralRing w → (G.Z ⟶ G.Z))
    (real : ∀ u, OddCohomology.realizes G.V₀ (q.action w) u (f u))
    (values : PicardValues (X := G.Z) (G.downstairs (C.bundle s₀.f)) P₀)
    (agree : ∀ u, values.value (f u) = (C.square s₀.f).pull u
      ((C.square s₀.f).L + (C.square s₀.f).L))


variable {δ : P₀ → (X₀ →+ P₀)}
    (reps : PicardRepresentatives G.V₀ G.downstairs C.inv δ)
    (pulls : ∀ t : G.Z ⟶ G.Z, Nonempty ((Scheme.Modules.pullback t.left).obj
      (G.downstairs (C.bundle s₀.f)) ≅ G.downstairs (values.value t)))
    {L : X.left.Modules} (sq : TensorSquare L M)
    (levels : ∀ j, affineAcyclic (OddCohomology.bundle M j))

local notation "B₁" => G.downstairs (C.bundle s₀.f)

include f real agree reps pulls sq levels in
theorem full_zero (j : OddIndex) : Subsingleton Γ(OddCohomology.bundle B₁ j,⊤) := by
  have inv := reps.inverse (C.bundle s₀.f)
  have fixed : C.inv (C.bundle s₀.f) = C.bundle s₀.f := by
    rw [C.fourth,map_nsmul,C.fixed]
  rw [fixed] at inv
  have multiple := values.symmetric_pull reps.faithful pulls inv j.n
  have zero := G.complement_zero sq.free_square j multiple
  let slices := G.slices f real values agree (reps.respects values pulls) sq (affine_initial levels) levels
  let e₀ := q.action w (q.projector ha hb b h i)
  exact slices.no_full_sections (reps.line _) G.r e₀ G.proj
    (fun z => ⟨⟨e₀ z,z,rfl⟩,rfl⟩) j zero

def cech_of_index (_D : G.SelectedGeometry)
    (cover : Atlas G.Z.left (inverseMap G.Z) (OddCohomology.identityPoint G.Z (IsLocalRing.closedPoint k)))
    (aff : ∀ j, affineAcyclic (OddCohomology.bundle B₁ j)) :
    CechData G.Z B₁ :=
  ⟨cover,SquareZero.odd_etale_reduced G.Z,reps.line _,aff,G.full_zero f real values agree reps pulls sq levels⟩

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

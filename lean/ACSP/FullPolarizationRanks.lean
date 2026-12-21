import ACSP.QuotientDualDegrees

/-! # The dimension formula in degree one at all odd levels -/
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
variable (Q : FullPower G) {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (v : Multiplicative X₁ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y))

variable {G Q v} (R : DualDegrees G Q v)
    [IsProper Y.hom] [AlgebraicGeometry.IsReduced G.Z.left] [IsCommMonObj G.Z]
    (D : SelectedGeometry G)
    {δ : P₀ → (X₀ →+ P₀)}
    (reps : PicardRepresentatives G.V₀ G.downstairs C.inv δ)
    (values : PicardValues (X := G.Z) (G.downstairs (C.bundle s₀.f)) P₀)
    (pulls : ∀ t : G.Z ⟶ G.Z, Nonempty ((Scheme.Modules.pullback t.left).obj
      (G.downstairs (C.bundle s₀.f)) ≅ G.downstairs (values.value t)))

local notation "B₁" => G.downstairs (C.bundle s₀.f)

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
include reps values pulls D in
theorem DualDegrees.at_level (j : OddIndex) :
    let N := OddCohomology.bundle B₁ j
    Q.mumford.euler N = -(Q.mumford.h N 1 : ℤ) ∧
    kernelLength ((R.associated (C.bundle s₀.f))^(j.n^2)) ((Q.mumford.euler N)^2) := by
  intro N
  have inv := reps.inverse (C.bundle s₀.f)
  have fixed : C.inv (C.bundle s₀.f) = C.bundle s₀.f := by
    rw [C.fourth,map_nsmul,C.fixed]
  rw [fixed] at inv
  have iso := values.symmetric_pull reps.faithful pulls inv j.n
  have line := free_bundle B₁ (reps.line _) j
  obtain ⟨nonzero,sign⟩ := G.full_euler Q D (j.n^2) (pow_pos j.odd.pos _) N line iso
  rw [← R.multiple]
  exact ⟨sign,R.rr D _ N line iso nonzero⟩

omit [IsProper X.hom] [AlgebraicGeometry.IsReduced X.left] in
include reps values pulls D in
theorem DualDegrees.ranks (data : CechData G.Z B₁)
    (comparison : Q.mumford.comparison data.cover) :
    FinitePolarizationRanks (R.associated (C.bundle s₀.f)) data := by
  have all := R.at_level D reps values pulls
  have := R.hom (C.bundle s₀.f)
  exact Q.mumford.ranks _ data comparison (fun j => (all j).1) (fun j => (all j).2)

end QuotientGeometry
end
end ACSP.Inversion.ProjectivePair.Cech

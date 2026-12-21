import ACSP.DualDescentCharacter
import ACSP.DeckCancelTensor

/-! # The Weil pairing on a single line bundle representing a dual point -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech Inversion.ProjectivePair.Cech.OddCohomology
open NumberField Hermitian Hermitian.QuaternionModel Hermitian.QuaternionModel.Hamilton
open scoped Quaternion Matrix
noncomputable section
open scoped Classical
open Sp Sp.Parameter IsDedekindDomain
attribute [local instance] PrimeTopology.field PrimeTopology.charZero FiniteIdeles.proper

variable {F I J k X₀ : Type} [Field F] [NumberField F] [Fintype I] [Field k] [CharP k 2]
    [AddCommGroup X₀] {W : TatePower F I k J} (q : TateQuotient W X₀)
    {X : Over (Spec (CommRingCat.of k))} [GrpObj X] {L : X.left.Modules}
    [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left] [IsAlgClosed k]
    {J' A : Type} [Fintype J'] [DecidableEq I] [DecidableEq J'] [AddCommGroup A]
    {O : Subring (Matrix (I × J') (I × J') Rational)} {C : SquareClass O A}
    {ev : O →+* AddMonoid.End X₀}
    (G : CechData X L) (M : PicardModel C ev L)
set_option maxHeartbeats 2400000


variable {Y H₀ V : Type} [AddCommGroup Y] [AddCommGroup H₀] [AddCommGroup V]
    (D : DualMaps F I k X₀ Y H₀ V) (f : H₀)


variable {P : Type} [AddCommGroup P]
    (E : P → X.left.Modules) (embed : Y →+ P) (b : P)


/-- On the algebraically trivial bundle B(β), the test is translation of
a trivializing section of [m]*B(β) by the point with Tate lift n. -/
def DualMaps.weilValue (B : Y → X.left.Modules)
    (u : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) : Prop :=
  ∀ (m : OddIndex) (v : OddPlace F) (n : Vec I (FieldAt v))
    (hn : m.n • n ∈ standardGroup v) (y : X₀), y = q.component v n →
    ∀ (e : DeckValue.translate u y ≫ times X m = times X m)
      (β : Y), m.n • β = 0 → ∀ a : kˣ,
    DeckValue.onLine X.hom (times X m) (B β) e a →
    a = (D.test v ⟨_,hn⟩ β).toMul

variable {u : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)}
    {invC : P →+ P} {δ : P → (X₀ →+ P)}

omit [IsCommMonObj X] [IsProper X.hom] [AlgebraicGeometry.IsIntegral X.left]
    [IsAlgClosed k] [DecidableEq I] in
theorem DualMaps.descent_of_weil (reps : PicardRepresentatives u E invC δ)
    (weil : D.weilValue q (fun β => E (embed β)) u) :
    D.descent q E embed b u := by
  intro m v n hn y hy e β hβ a ha
  apply weil m v n hn y hy e β hβ a
  let I := Scheme.Modules.pullbackId X.left
  obtain ⟨t⟩ := reps.add (𝟙 X.left) b (embed β)
  let T := t.transport (I.app _).symm (I.app _).symm (I.app _)
  exact DeckValue.cancel T (reps.line b) (reps.line (embed β)) ha

end
end ACSP.Arithmetic.HamiltonSplit

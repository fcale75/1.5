import ACSP.HamiltonCechData
import ACSP.HamiltonPowerTransfer
import ACSP.DeckPolarization
import ACSP.LinePicardRepresentatives
import ACSP.DualThetaPairing

/-! # The theta commutator from the character defining the Weil pairing -/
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

/-- The interpretation of the dual evaluation. If the difference of two
bundles represents β in the dual, the character of its pullback by [m]
evaluated at y is the Weil evaluation against the integral vector m n.
This statement only concerns [m], the Picard representatives and the
test on dual points. It does not mention theta groups. -/
def DualMaps.descent
    (u : Multiplicative X₀ ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)) : Prop :=
  ∀ (m : OddIndex) (v : OddPlace F) (n : Vec I (FieldAt v))
    (hn : m.n • n ∈ standardGroup v) (y : X₀), y = q.component v n →
    ∀ (e : DeckValue.translate u y ≫ times X m = times X m)
      (β : Y), m.n • β = 0 → ∀ a : kˣ,
    DeckValue.value X.hom (times X m) (E (b + embed β)) (E b) e a →
    a = (D.test v ⟨_,hn⟩ β).toMul

variable (G₁ : CechData X (E b)) (M₁ : PicardModel C ev (E b))

theorem CechData.pairing_of_descent
    (trans : ∀ x, Nonempty ((Scheme.Modules.pullback
      (DeckValue.translate M₁.points x)).obj (E b) ≅ E (b + embed (D.ev f x))))
    (des : D.descent q E embed b M₁.points) :
    D.ThetaPairing (G₁.levels q M₁) f := by
  intro j v x y n hy hn
  let r : PointGroup X₀ j := x.toMul
  let s : PointGroup X₀ j := y.toMul
  have eq : (j*j).n = j.n^2 := (sq j.n).symm
  obtain ⟨u,w,hu,hw⟩ := q.upper_points j r s
  have e := DeckValue.fixed M₁.points (z := s.toAdd.val) (j := j*j)
    (by rw [eq]; exact s.toAdd.property)
  obtain ⟨a,ha⟩ := DeckValue.polar_value M₁.points M₁.pic G₁.line j r s u hu e
  have lift := DeckValue.upper M₁.points j r s u w hu hw e ha
  have result := G₁.lower_pair q M₁ j r s u w hu hw lift
  have hn' : (j*j).n • n ∈ standardGroup v := by rw [eq]; exact hn
  have kill : (j*j).n • D.ev f r.toAdd.val = 0 := by
    rw [eq,← map_nsmul,r.toAdd.property,map_zero]
  have p := des (j*j) v n hn' s.toAdd.val hy e _ kill a
    (DeckValue.replacement (trans r.toAdd.val).some.symm ha)
  rw [p] at result
  have same : (⟨(j*j).n • n,hn'⟩ : standardGroup v) = ⟨j.n^2 • n,hn⟩ :=
    Subtype.ext (congrArg (fun l : ℕ => l • n) eq)
  rw [same] at result
  exact result

end
end ACSP.Arithmetic.HamiltonSplit

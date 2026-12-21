import ACSP.LineRootRestriction
import ACSP.LineFrameMultiplication

/-! # Constructing the first bundle with no auxiliary product variety -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory
open ACSP.Arithmetic.HamiltonSplit LocalFunctions LocalFrameMap
noncomputable section
variable {k P H : Type} [Field k] [AddCommGroup P] [AddCommGroup H]
    {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of k)}
    {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {E : H → X.Modules} {R : LocalFunctions k P} {a : H}
    {tr : P → (X ⟶ X)} {neg : X ⟶ X}
set_option maxHeartbeats 1600000
namespace RootRestriction
variable (D : RootRestriction E a tr neg)
    (B : PointFrames p r (E ((a+a)+(a+a)))) (g : PointFrames.Germs r R)
    (shift : ∀ x y, r y ≫ tr x = r (y+x)) (inv : ∀ x, r x ≫ neg = r (-x))

variable [AlgebraicGeometry.IsReduced X] [JacobsonSpace X]

include D g shift inv in
theorem from_multiplication
    (regNeg : R.RegularMap R Neg.neg)
    (reg : ∀ n : ℕ, R.RegularMap R (fun x => n • x))
    (mul : ℕ → (X ⟶ X)) (points : ∀ n x, r x ≫ mul n = r (n • x))
    (iso : ∀ n, Nonempty ((Scheme.Modules.pullback (mul n)).obj (E ((a+a)+(a+a))) ≅
        E (n^2 • ((a+a)+(a+a))))) :
    ∃ Q : LocalFunctions.FirstBundle k P, Q.functions = R ∧ Q.functions.Same Q.M B.coordinates := by
  obtain ⟨s,hs⟩ := D.effective
  let A := D.frames B a
  let b := (a+a)+(a+a)
  have eq : R.Same (D.fourth B) (D.frames B b).coordinates :=
    PointFrames.class_fourth (D.frames B) g D.add a (D.frames B b)
  let Q : LocalFunctions.FirstBundle k P := {
    functions := R
    N := D.root B
    s := A.toFunctions g A.compatible_coordinates s
    nz := A.nonzero_section g s hs
    square := D.square B g shift
    regular_nsmul := reg
    regular_neg := regNeg
    symmetric := D.inversion B g inv
    power := fun n => PointFrames.class_multiple (D.frames B) g D.add b eq n (mul n)
      (points n) (reg n) (iso n) }
  exact ⟨Q,rfl,D.fourth_class B g⟩

end RootRestriction
end
end ACSP.Inversion.ProjectivePair.Cech

import ACSP.LineFramePullClass

/-! # Addition of Picard classes on the restricted line bundles -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
open LocalFunctions
variable [AddCommGroup P] {R : LocalFunctions k P}
    {H : Type} [AddCommGroup H] {E : H → X.Modules}
    (A : ∀ a, PointFrames p r (E a)) (g : Germs r R)
    (add : ∀ a b, Nonempty (TensorPairing (E a) (E b) (E (a+b))))

include add g in
theorem class_add (a b : H) :
    R.Same ((A a).coordinates * (A b).coordinates) (A (a+b)).coordinates :=
  (A (a+b)).same_tensor (A a) (A b) (add a b).some g

include add g in
theorem class_square (a : H) (d : P →+ H)
    (tr : ∀ x, R.Same (move (A a).coordinates x) (A (a+d x)).coordinates) (x y : P) :
    R.Same (move (A a).coordinates x * move (A a).coordinates y)
      (move (A a).coordinates (x+y) * (A a).coordinates) := by
  have h := (R.same_mul (tr x) (tr y)).chain (class_add A g add _ _)
  have t := (R.same_mul (tr (x+y)) (same_self R (A a).coordinates)).chain
    (class_add A g add _ _)
  have eq : a + d x + (a + d y) = a + d (x+y) + a := by
    rw [map_add]
    abel
  rw [eq] at h
  exact h.chain t.reverse

include add g in
theorem class_fourth (a : H) (B : PointFrames p r (E ((a+a)+(a+a)))) :
    R.Same (((A a).coordinates*(A a).coordinates)*((A a).coordinates*(A a).coordinates))
      B.coordinates :=
  B.same_fourth (A (a+a)) (A a) g (add a a).some (add (a+a) (a+a)).some

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

import ACSP.LineFramePicardSum
import ACSP.FramePicardPowers

/-! # From an actual multiplication isomorphism to an equality of frame classes -/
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
theorem class_multiple (b : H) {F : LocalFunctions.Frame k P} (eq : R.Same F (A b).coordinates)
    (n : ℕ) (m : X ⟶ X) (hm : ∀ x, r x ≫ m = r (n • x))
    (reg : R.RegularMap R (fun x => n • x))
    (pull : Nonempty ((Scheme.Modules.pullback m).obj (E b) ≅ E (n^2 • b))) :
    R.Same (multiple F n) (F^(n^2)) :=
  multiple_of_class (fun a => (A a).coordinates) (class_add A g add) eq n reg
    ((A b).pull_class m (fun x => n • x) hm g (A (n^2 • b)) pull.some)

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

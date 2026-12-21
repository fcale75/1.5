import ACSP.PointGermTopology

/-! # Local functions obtained from the scheme and its translations -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointGerm
variable (r : P → (Spec (CommRingCat.of k) ⟶ X))

variable [AddCommGroup P] [PreirreducibleSpace X] [JacobsonSpace X]
    {r} (rat : ∀ x, r x ≫ p = 𝟙 _)
    (cover : ∀ z : X, IsClosed ({z} : Set X) → ∃ x, origin (r x) = z)
    (shift : P → (X ⟶ X)) (move : ∀ a y, r y ≫ shift a = r (y + a))
    (neg : X ⟶ X) (inv : ∀ y, r y ≫ neg = r (-y))

def functions : LocalFunctions k P where
  top := top r
  irr := preirreducible r cover
  plus a := continuous_lift r (fun y => a + y) (shift a) (fun y => by rw [move,add_comm])
  minus a := continuous_lift r (fun y => a - y) (neg ≫ shift a)
    (fun y => by rw [← Category.assoc,inv,move,sub_eq_add_neg,add_comm])
  ring := ring rat
  translate _ a _ h := Regular.pull (fun y => y + a) (shift a) (move a) h
  cancel _ _ _ := Regular.cancel
  nonzero _ _ := nonzero r

theorem germs : PointFrames.Germs r (functions rat cover shift move neg inv) :=
  fun _ _ => Iff.rfl

end PointGerm
end
end ACSP.Inversion.ProjectivePair.Cech

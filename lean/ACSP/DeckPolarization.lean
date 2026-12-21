import ACSP.OddEvaluationSheaf
import ACSP.DeckUpperLifts
import ACSP.DeckValueUnique

/-! # The character attached to a translated line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {L M N : X.Modules} {f r t x y : X ⟶ X}

namespace DeckValue
set_option maxHeartbeats 1200000

open MonObj OddCohomology
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsCommMonObj A]
    (u : Multiplicative G ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A))
    {B : A.left.Modules} (V : PicardValues (X := A) B H)

include V in
theorem translate_iso (j : OddIndex) (x : PointGroup G j) (s : PointGroup G (j*j))
    (hs : (j*j).n • s.toAdd.val = x.toAdd.val) :
    Nonempty ((pullback (times A (j*j))).obj ((pullback (translate u x.toAdd.val)).obj B) ≅
      (pullback (times A (j*j))).obj B) := by
  have b := move_times u s.toAdd.val (j*j)
  rw [hs] at b
  obtain ⟨i⟩ := V.invariant u (j*j) s
  exact ⟨transitionIso B rfl ≪≫ (transitionIso B b).symm ≪≫ i⟩

variable [AlgebraicGeometry.IsIntegral A.left] [IsProper A.hom]

include V in
theorem polar_value (line : locallyFreeOne B) (j : OddIndex)
    (x y : PointGroup G j) (s : PointGroup G (j*j))
    (hs : (j*j).n • s.toAdd.val = x.toAdd.val)
    (e : translate u y.toAdd.val ≫ times A (j*j) = times A (j*j)) :
    ∃ a, value A.hom (times A (j*j)) ((pullback (translate u x.toAdd.val)).obj B) B e a := by
  obtain ⟨i⟩ := translate_iso u V j x s hs
  exact exists_value (OddCohomology.identity_rat (X := A)) (Over.w ((𝟙 A)^(j*j).n))
    (free_bundle B line (j*j)) i e

end DeckValue
end
end ACSP.Inversion.ProjectivePair.Cech

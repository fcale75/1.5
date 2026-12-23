import ACSP.ComparisonSpecialize
import ACSP.ProperFiberRestriction
import ACSP.ThetaTangentFibers

namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ProjectivePair.Cech ProjectivePair.Cech.FirstSpace ProjectivePair.Cech.LocalFrameMap
open ACSP.TwoLines.FiniteKernel KernelCoordinates ThetaScheme ComparisonPairing
noncomputable section
set_option maxHeartbeats 4800000
variable {k : Type} [Field k] (C : FirstSpace k) [GrpObj C.overSpace]
    {Y W V : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    {φ : C.overSpace ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    (line : locallyFreeOne C.L) (t : Lift C D line)
    {H : (C.overSpace ⨯ Y).left.Modules} {M : C.X.Modules}
    (T : Family φ C.L H M) (l : locallyFreeOne H) (m : locallyFreeOne M)
local notation "G" => C.overSpace
variable {z z' w a b : W ⟶ C.overSpace} {s : W ⟶ base k D.R}
    {u : W ⟶ C.overSpace ⨯ Y}

theorem translated_first (e : z * (s ≫ D.inclusionMap) = z')
    (hu : prod.lift w (z ≫ φ) = u) : prod.lift w (z' ≫ φ) = u := by
  rw [← e,mul_comp,Category.assoc,D.inclusionMap_zero,comp_one,_root_.mul_one,hu]

/-- Translation of the L factor determines a map of the M factors. -/
theorem translate_second (e : z * (s ≫ D.inclusionMap) = z')
    (hu : prod.lift w (z ≫ φ) = u) (ha : w * z = a) (hb : w * z' = b)
    (d : a * (s ≫ D.inclusionMap) = b) :
    ∃ j, (atPoint T l m (translated_first C D e hu) hb).Respects
      (atPoint T l m hu ha) (Iso.refl _) j (move C D line t a s b d) :=
  TensorPairing.cancel_first _ _ _ _ (pullback_line_class u.left l)
    (pullback_line_class z'.left m) (pullback_line_class z.left m)

end
end ACSP.Inversion.UniversalShift

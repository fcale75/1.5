import ACSP.ProperProductFunctions
import ACSP.FlatFrameSections
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
noncomputable section
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] {X W : Over (Spec (CommRingCat.of k))}

theorem proper_projection_functions (X W : Over (Spec (CommRingCat.of k)))
    [GrpObj X] [AlgebraicGeometry.IsIntegral X.left] [IsProper X.hom]
    (U : W.left.Opens) (hU : IsAffineOpen U) :
    IsIso ((prod.snd : X ⨯ W ⟶ W).left.app U) := by
  let r := (prod.fst : X ⨯ W ⟶ X).left
  let q := (prod.snd : X ⨯ W ⟶ W).left
  have sq : IsPullback r q X.hom W.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (prod.fst : X ⨯ W ⟶ X) prod.snd) (prodIsProd X W)
  have h : q ⁻¹ᵁ U = r ⁻¹ᵁ ⊤ ⊓ q ⁻¹ᵁ U := by simp
  have w := (isIso_pushoutSection_iff sq (US := ⊤) (UT := U) (UX := ⊤)
    (by simp) le_rfl h).mp
      (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right sq _ _ h
        (isAffineOpen_top _) hU
        (X.hom.isCompact_preimage (isAffineOpen_top _).isCompact)
        (X.hom.isQuasiSeparated_preimage (isAffineOpen_top _).isQuasiSeparated))
  have a := proper_functions (show η[X].left ≫ X.hom = 𝟙 _ from Over.w _)
  simp only [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE] at a ⊢
  exact w.isIso_inr_of_isIso a

end
end ACSP.Inversion.ProjectivePair.Cech

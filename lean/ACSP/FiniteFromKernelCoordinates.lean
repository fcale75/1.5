import ACSP.KernelCoverSquare
import ACSP.IsogenyDegreeTower
import Mathlib.AlgebraicGeometry.PullbackCarrier

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj ACSP.TwoLines.FiniteKernel
noncomputable section
set_option maxHeartbeats 2600000

theorem finite_of_self_square {X Y P : Scheme.{0}} {f : X ⟶ Y}
    {p q : P ⟶ X} (sq : IsPullback p q f f) [IsFinite p] [IsProper f] : IsFinite f := by
  refine (IsFinite.iff_isProper_and_locallyQuasiFinite f).mpr
    ⟨inferInstance,LocallyQuasiFinite.of_finite_preimage_singleton _ (fun y => ?_)⟩
  by_cases a : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := a
    apply ((p.finite_preimage_singleton x).image q).subset
    intro z hz
    obtain ⟨w,hw,hw'⟩ := Scheme.exists_preimage_of_isPullback sq x z
      (show f x = f z from Eq.symm hz)
    exact ⟨w,hw,hw'⟩
  · exact Set.finite_empty.subset (fun x hx => (a ⟨x,hx⟩).elim)

variable {k : Type} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
    [GrpObj X] [GrpObj Y] {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)

include D in
/-- A proper group homomorphism with finite scheme kernel is finite. -/
theorem finite_map [IsProper X.hom] [IsProper Y.hom] : IsFinite φ.left := by
  have h : IsPullback (𝟙 X) φ φ (𝟙 Y) := by
    refine IsPullback.mk' (by simp) ?_ ?_
    · intro T x y e _
      simpa using e
    · intro T x y e
      exact ⟨x,Category.comp_id _,e.trans (Category.comp_id _)⟩
  have fin : IsFinite (base k D.R).hom :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap k D.R))).mpr
      (RingHom.finite_algebraMap.mpr inferInstance)
  have prodSq : IsPullback (prod.fst : X ⨯ base k D.R ⟶ X).left
      (prod.snd : X ⨯ base k D.R ⟶ base k D.R).left X.hom (base k D.R).hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst : X ⨯ base k D.R ⟶ X) prod.snd) (prodIsProd _ _)
  have : IsFinite (prod.fst : X ⨯ base k D.R ⟶ X).left :=
    MorphismProperty.of_isPullback prodSq.flip fin
  have := FiniteDegree.proper_map φ
  exact finite_of_self_square (D.kernelAction_scheme h)

end
end ACSP.Inversion.KernelCoordinates

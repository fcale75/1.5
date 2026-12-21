import ACSP.PicardKernelTwist

/-! # The universal kernel condition from the classifying morphism -/
namespace ACSP.Inversion.UniversalShift
open AlgebraicGeometry CategoryTheory ProjectivePair.Cech ProjectivePair.Cech.FirstSpace
open ProjectivePair.Cech.PicardSystem
noncomputable section
variable {k A B : Type} [Field k] [AddCommGroup A] [AddCommGroup B]
    (C : FirstSpace k) [GrpObj C.overSpace]
    {Y : Over (Spec (CommRingCat.of k))} [GrpObj Y]
    (φ : C.overSpace ⟶ Y) [IsMonHom φ] (line : LocalFrameMap.locallyFreeOne C.L)
    (H : Poincare C.overSpace) (P : PicardSystem C.overSpace.left A)
    (Q : PicardSystem (Limits.prod C.overSpace C.overSpace).left B)
set_option maxHeartbeats 3400000

theorem of_translation (j : Y ⟶ H.parameter) (a : A) (i : C.L ≅ P.rep a)
    (h : PicardSystem.Classifies H.bundle P Q (translationFamily P Q a) (φ ≫ j)) :
    Classifies C line φ := by
  intro R _ _ _ _ aug x hx
  let van := C.scalarAcyclic line R
  let u := (C.fromBase aug van).underlying
  let v := (C.fromScalars aug van).projection
  let s := C.shift aug van x
  have t := kernel_twist H P Q φ j a h u v x hx
  rw [← C.shift_first aug van x] at t
  obtain ⟨D,ld,⟨T⟩⟩ := t
  have e := (Scheme.Modules.pullback u.left).mapIso i
  exact ⟨D,ld,⟨T.transport e (Iso.refl _) ((Scheme.Modules.pullbackComp s.left u.left).symm.app _
    ≪≫ (Scheme.Modules.pullback s.left).mapIso e.symm)⟩⟩

end
end ACSP.Inversion.UniversalShift

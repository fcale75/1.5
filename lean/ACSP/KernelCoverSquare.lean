import ACSP.KernelCoverTranslation

namespace ACSP.Inversion.KernelCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj
open ACSP.TwoLines.FiniteKernel ProjectivePair.Cech.LocalFrameMap
noncomputable section
variable {k : Type} [Field k]
    {X Y U V : Over (Spec (CommRingCat.of k))} [GrpObj X] [GrpObj Y]
    {φ : X ⟶ Y} [IsMonHom φ] (D : KernelCoordinates φ)
    {a : U ⟶ X} {f : U ⟶ V} {b : V ⟶ Y} (sq : IsPullback a f φ b)
set_option maxHeartbeats 2500000

theorem kernelAction_square :
    IsPullback (prod.fst : U ⨯ base k D.R ⟶ U) (D.kernelAction sq) f f := by
  refine IsPullback.mk' (D.kernelAction_second sq).symm ?_ ?_
  · intro T x y e h
    apply prod.hom_ext e
    apply (cancel_mono D.inclusionMap).mp
    have j := congrArg (fun t => t ≫ a) h
    simp only [Category.assoc,kernelAction_first,comp_mul] at j
    rw [← Category.assoc x prod.fst,e,Category.assoc] at j
    rw [Category.assoc,Category.assoc]
    exact mul_left_cancel j
  · intro T x y e
    have h : (x ≫ a) ≫ φ = (y ≫ a) ≫ φ := by
      rw [Category.assoc,Category.assoc,sq.w,← Category.assoc,e,Category.assoc]
    obtain ⟨t,ht⟩ := D.factor_difference _ _ h
    refine ⟨prod.lift x t,prod.lift_fst _ _,?_⟩
    apply sq.hom_ext
    · rw [Category.assoc,kernelAction_first,comp_mul,prod.lift_fst_assoc,prod.lift_snd_assoc,ht]
    · rw [Category.assoc,kernelAction_second,prod.lift_fst_assoc,e]

theorem kernelAction_scheme :
    IsPullback (prod.fst : U ⨯ base k D.R ⟶ U).left (D.kernelAction sq).left f.left f.left :=
  (D.kernelAction_square sq).map (Over.forget _)

end
end ACSP.Inversion.KernelCoordinates

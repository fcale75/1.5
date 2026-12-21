import ACSP.PicardValueOver

/-! # Pulling a family on X back to E induces a morphism of dual varieties

The compatibility on points identifies the fibres. Reducedness is
used only for the source Y of the induced morphism. -/
namespace ACSP.Arithmetic.HamiltonSplit
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonObj Inversion Inversion.ProjectivePair
open Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem
noncomputable section
variable {k A B C D U V : Type} [Field k] [IsAlgClosed k]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup U] [AddCommGroup V]
    {X Y E F : Over (Spec (CommRingCat.of k))} [GrpObj Y] [GrpObj E] [GrpObj F]
    [IsProper E.hom] [IsReduced E.left] [IsProper Y.hom] [IsReduced Y.left]
    {u : Multiplicative U ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ F)}
    {v : Multiplicative V ≃* (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Y)}
    {P : PicardSystem X.left A} {R : PicardSystem E.left B}
    {embed : V →+ A} {inc : U →+ B}
    {S : PicardProducts X} {T : PicardProducts E}
attribute [local instance] PicardProducts.c
set_option maxHeartbeats 4400000

theorem closedDual.pull (target : closedDual u inc T R.rep)
    (source : dualInPicard v embed S P.rep)
    (Q : PicardSystem Y.left C) (M : PicardSystem (E ⨯ Y).left D)
    (a : E ⟶ X) (d : V → U)
    (eq : ∀ y, P.pullClass R a.left (embed y) = inc (d y)) :
    ∃ g : Y ⟶ F, ∀ y : V, v (.ofAdd y) ≫ g = u (.ofAdd (d y)) := by
  obtain ⟨j,hj⟩ := source
  obtain ⟨i,closed,hi⟩ := target
  let b := prod.map a j
  have line : locallyFreeOne ((Scheme.Modules.pullback b.left).obj S.universal.bundle) := by
    intro y
    obtain ⟨W,h,e,t⟩ := S.universal.line (b.left y)
    exact ⟨b.left ⁻¹ᵁ W,h,_,inverseImage_frame b.left t⟩
  obtain ⟨c,⟨hc⟩⟩ := M.onto _ line
  obtain ⟨f,hf,_⟩ := T.universal.universal Q M c
  have point (y : V) : v (.ofAdd y) ≫ f = u (.ofAdd (d y)) ≫ i := by
    apply hf.value_over R T.double
    let r := prod.lift (𝟙 E) (toBase E ≫ v (.ofAdd y))
    let s := prod.lift (𝟙 X) (toBase X ≫ v (.ofAdd y) ≫ j)
    have comm : r ≫ b = a ≫ s := by
      apply prod.hom_ext
      · simp [r,b,s]
      simp [r,b,s,← Category.assoc,comp_toBase]
    have same : M.pullClass R r.left c = P.pullClass R a.left (embed y) := by
      apply R.faithful
      refine ⟨(M.comparison R r.left c).symm ≪≫
        (Scheme.Modules.pullback r.left).mapIso hc.symm ≪≫
        (Scheme.Modules.pullbackComp r.left b.left).app _ ≪≫ ?_⟩
      rw [← Over.comp_left,comm,Over.comp_left]
      exact (Scheme.Modules.pullbackComp a.left s.left).symm.app _ ≪≫
        (Scheme.Modules.pullback a.left).mapIso (hj y).some ≪≫ P.comparison R a.left _
    rw [show M.pullClass R (prod.lift (𝟙 E) (toBase E ≫ v (.ofAdd y))).left c = _ from same,eq]
    exact hi _
  obtain ⟨g,hg⟩ := factor_on_points f i (by
    intro x
    obtain ⟨y,rfl⟩ := v.surjective x
    exact ⟨_,point y.toAdd⟩)
  refine ⟨g,fun y => ?_⟩
  ext1
  apply (cancel_mono i.left).mp
  exact congrArg Over.Hom.left (show (v (.ofAdd y) ≫ g) ≫ i = u (.ofAdd (d y)) ≫ i by
    rw [Category.assoc,hg,point])

end
end ACSP.Arithmetic.HamiltonSplit

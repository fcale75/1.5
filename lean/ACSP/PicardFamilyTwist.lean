import ACSP.PicardUniversalFamily

/-! # Families of invertible sheaves modulo twists from the base -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardSystem
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap
noncomputable section
variable {k B C : Type} [Field k] [AddCommGroup B] [AddCommGroup C]
    {X Y Z : Over (Spec (CommRingCat.of k))}
set_option maxHeartbeats 2400000

/-- The universal family pulled back by f gives M up to tensoring
with the pullback of an invertible sheaf from the parameter space Y. -/
def FamilyTwist (L : (X ⨯ Z).left.Modules) (M : (X ⨯ Y).left.Modules) (f : Y ⟶ Z) : Prop :=
  ∃ N : Y.left.Modules, locallyFreeOne N ∧ Nonempty
    (TensorPairing ((Scheme.Modules.pullback (prod.map (𝟙 X) f).left).obj L)
      ((Scheme.Modules.pullback (prod.snd : X ⨯ Y ⟶ Y).left).obj N) M)

theorem classifies_iff_twist (L : (X ⨯ Z).left.Modules) (line : locallyFreeOne L)
    (Q : PicardSystem Y.left B) (R : PicardSystem (X ⨯ Y).left C) (a : C) (f : Y ⟶ Z) :
    Classifies L Q R a f ↔ FamilyTwist L (R.rep a) f := by
  let p := (prod.snd : X ⨯ Y ⟶ Y).left
  let j := (prod.map (𝟙 X) f).left
  constructor
  · rintro ⟨b,⟨u⟩⟩
    let c := Q.pullClass R p b
    have h : a - c + c = a := sub_add_cancel _ _
    let t := R.product (a-c) c
    rw [h] at t
    exact ⟨Q.rep b,Q.line b,⟨t.transport u (Q.comparison R p b) (Iso.refl _)⟩⟩
  · rintro ⟨N,ln,⟨t⟩⟩
    obtain ⟨b,⟨u⟩⟩ := Q.onto N ln
    have h : locallyFreeOne ((Scheme.Modules.pullback j).obj L) := by
      intro x
      obtain ⟨U,hx,s,hs⟩ := line (j x)
      exact ⟨_,hx,_,inverseImage_frame j hs⟩
    obtain ⟨c,⟨w⟩⟩ := R.onto _ h
    let i := (Scheme.Modules.pullback p).mapIso u ≪≫ Q.comparison R p b
    have eq := R.sum_of_pairing (t.transport w.symm i.symm (Iso.refl _))
    refine ⟨b,?_⟩
    change Nonempty ((Scheme.Modules.pullback j).obj L ≅ R.rep (a - Q.read R p b))
    rw [← eq,add_sub_cancel_right]
    exact ⟨w⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardSystem

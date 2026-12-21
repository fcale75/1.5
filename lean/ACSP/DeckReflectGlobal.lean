import ACSP.DeckReflectLocal
import ACSP.PicardSystem

/-! # A trivial character descends a frame to the original line bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap
open AlgebraicGeometry CategoryTheory
noncomputable section
variable {X Y : Scheme.{0}} {M : X.Modules} {U : X.Opens}
    {f : Y ⟶ X} {G : Type} [Group G]
set_option maxHeartbeats 1700000

theorem LineAction.reflect (A : LineAction f M G) (free : locallyFreeOne M)
    (t : Γ(M,⊤)) (h : FrameOn ((Scheme.Modules.pullback f).obj M) (f ⁻¹ᵁ ⊤)
      (pullSection f M ⊤ t)) : FrameOn M ⊤ t := by
  apply frame_of_near
  intro x hx
  obtain ⟨V,i,⟨aff,e,fr⟩,mem⟩ := affine_frame free ⊤ x hx
  have gen : TensorFrame.Generator Γ(Y,f ⁻¹ᵁ V) (pullSection f M V (res M i t)) := by
    have eq : pullSection f M V (res M i t) =
        res ((Scheme.Modules.pullback f).obj M) (f.preimage_mono i) (pullSection f M ⊤ t) :=
      naturality (pull f M) i t
    rw [eq]
    exact h _ _
  have localFrame := onFunctions.frame A aff fr gen
  refine ⟨V,i,mem,fun W b => ?_⟩
  have hw := localFrame W b
  unfold res at hw
  rw [SectionProduct.restrict_twice] at hw
  exact hw

variable {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
    {z : Spec (CommRingCat.of k) ⟶ X}
    [AlgebraicGeometry.IsIntegral X] [UniversallyClosed p]
    {m : X ⟶ X} [IsFinite m] [Etale m] [Surjective m] (D : Translations m G)
    {C : Type} [AddCommGroup C] (P : PicardSystem X C)
    (rat : z ≫ p = 𝟙 _) (over : m ≫ p = p)

include rat over in
theorem Translations.trivial_class {a : C}
    (h : ∀ g, DeckValue.onLine p m (P.rep a) (D.over g) 1) : a = 0 := by
  obtain ⟨s,hs,_⟩ := h 1
  have fixed (g : G) : onSections p (deckAct (D.over g) (P.rep a)) ⊤ s = s := by
    exact ((h g).action rat over s).trans (one_smul k _)
  let A := D.action (P.line a)
  obtain ⟨t,ht⟩ := (A.descent (P.line a)).descend p ⊤ s fixed
  apply P.zero_of_frame (v := t)
  apply A.reflect (P.line a)
  change pullSection m (P.rep a) ⊤ t = s at ht
  rw [ht]
  exact hs

end
end ACSP.Inversion.ProjectivePair.Cech.LocalFrameMap

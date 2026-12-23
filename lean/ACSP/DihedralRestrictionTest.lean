import ACSP.DihedralNonzeroChain

/-! # A point where the product bundle has a section and the original bundle has none -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap BundleChain
noncomputable section
set_option maxHeartbeats 1800000
namespace SectionDivisor
variable {X Y Z : Scheme.{0}} {f : Y ⟶ X} {j : Z ⟶ X} {g : X ⟶ Y}
    {h : Y ⟶ Z} {L P : X.Modules} {N : Z.Modules} {M : Y.Modules}
variable {k : Type} [Field k] {q : Y ⟶ Spec (CommRingCat.of k)}
    {p : X ⟶ Spec (CommRingCat.of k)}
    {e : Spec (CommRingCat.of k) ⟶ Y} [AlgebraicGeometry.IsIntegral Y]
    [UniversallyClosed q]

theorem restriction_test (p : X ⟶ Spec (CommRingCat.of k))
    (rat : e ≫ q = 𝟙 _) (line : locallyFreeOne M)
    (ret : f ≫ g = 𝟙 Y) (inc : h ≫ j = f)
    (i : (pullback j).obj L ≅ (pullback j).obj P)
    (a : (pullback f).obj L ≅ M)
    (t : M ⟶ (pushforward g).obj P) (s : Γ(M,⊤))
    {W : Scheme.{0}} (w : W ⟶ Y)
    (nz : (LocalFrameMap.pull (w ≫ f) P).app ⊤ (t.app ⊤ s) ≠ 0)
    (van : ∀ x, (LocalFrameMap.pull (w ≫ f) L).app ⊤ x = 0) :
    ∃ (b : (pushforward j).obj ((pullback j).obj P) ⟶ (pushforward f).obj M)
      (c : M ⟶ (pushforward g).obj ((pushforward j).obj ((pullback j).obj P))),
      alongSection i ≫ b = alongSection a ∧ IsIso (chain ret c b) ∧
      ¬ Function.Surjective (onSections p (alongSection i) ⊤) := by
  obtain ⟨b,u,fac,prod⟩ := factor_restrictions inc i a
  let c := t ≫ (pushforward g).map (LocalFrameMap.pull j P)
  have eq : b.app ⊤ (c.app ⊤ s) = (alongSection u).app ⊤ (t.app ⊤ s) :=
    congrArg (fun m : P ⟶ (pushforward f).obj M => m.app ⊤ (show Γ(P,⊤) from t.app ⊤ s)) prod
  have nonzero : (LocalFrameMap.pull w M).app ⊤ (b.app ⊤ (c.app ⊤ s)) ≠ 0 := by
    rw [eq]
    exact fun hz => nz ((composite_zero u (t.app ⊤ s) w).mp hz)
  refine ⟨b,c,fac,nonzero_chain rat line ret c b s ?_,?_⟩
  · intro z
    apply nonzero
    rw [z]
    change (LocalFrameMap.pull w M).app ⊤ (0 : Γ(M,⊤)) = 0
    rw [map_zero]
  intro sur
  obtain ⟨x,hx⟩ := sur (c.app ⊤ s)
  have val : b.app ⊤ (c.app ⊤ s) = (alongSection a).app ⊤ x := by
    have hx' : (alongSection i).app ⊤ x = c.app ⊤ s := hx
    rw [← hx']
    exact congrArg (fun m : L ⟶ (pushforward f).obj M => m.app ⊤ x) fac
  apply nonzero
  rw [val]
  exact (composite_zero a x w).mpr (van x)

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech

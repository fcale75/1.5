import ACSP.DihedralAffineQuotient

/-! # The defining property of a scheme-theoretic zero locus -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules LocalFrameMap FirstPull
noncomputable section
set_option maxHeartbeats 1800000
variable {X Y Z W : Scheme.{0}} {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {U : X.Opens} {j : Y ⟶ X} {f : Z ⟶ X} {g : W ⟶ Z}
namespace SectionDivisor

def CutsOut (s : Γ(L,⊤)) (j : Y ⟶ X) : Prop :=
  ∀ (Z : Scheme.{0}) (t : Z ⟶ X),
    (pull t L).app ⊤ s = 0 ↔ ∃ u : Z ⟶ Y, u ≫ j = t

theorem along_zero (i : (pullback f).obj L ≅ N) (s : Γ(L,⊤)) :
    (alongSection i).app ⊤ s = 0 ↔ (pull f L).app ⊤ s = 0 := by
  have e : alongSection i = pull f L ≫ (pushforward f).map i.hom :=
    (pullbackPushforwardAdjunction f).homEquiv_unit _ _ _
  rw [e]
  have inj := DivisorSequence.top_injective ((pushforward f).map i.hom)
  have h : ((pushforward f).map i.hom).app ⊤ ((pull f L).app ⊤ s) = 0 ↔
      (pull f L).app ⊤ s = 0 := by
    exact ⟨fun u => inj (u.trans (map_zero _).symm),fun u => by rw [u,map_zero]⟩
  exact h

theorem composite_zero (i : (pullback f).obj L ≅ N) (s : Γ(L,⊤)) (t : W ⟶ Z) :
    (pull t N).app ⊤ ((alongSection i).app ⊤ s) = 0 ↔
    (pull (t ≫ f) L).app ⊤ s = 0 := by
  have e : t ≫ f = t ≫ f := rfl
  let a := Iso.refl ((pullback t).obj N)
  rw [← along_zero (compositeIso e i a),← composite_along,along_refl]
  let b := (combineImages f e).hom.app ((pullback t).obj N)
  change _ ↔ b.app ⊤ ((pull t N).app ⊤ ((alongSection i).app ⊤ s)) = 0
  let z : Γ((pullback t).obj N,⊤) := (pull t N).app ⊤ ((alongSection i).app ⊤ s)
  have hz := combined_global f e ((pullback t).obj N) z
  exact ⟨fun u => hz.trans u,fun u => hz.symm.trans u⟩

end SectionDivisor
end
end ACSP.Inversion.ProjectivePair.Cech

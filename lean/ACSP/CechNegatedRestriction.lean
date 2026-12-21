import ACSP.CechChainTwice

/-! # Vanishing on a slice after a lift over the projection -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

variable {a : X ⟶ X} {v : Y ⟶ Y} {d : Y ⟶ X} {π : X ⟶ Y}
    [AlgebraicGeometry.IsIntegral Y] [UniversallyClosed q]
    {z : Spec (CommRingCat.of k) ⟶ Y} (rat : z ≫ q = 𝟙 _)
    (free : LocalFrameMap.locallyFreeOne M)
    {b : Y ⟶ X} (proj : a ≫ π = π)
    (α : L ⟶ (pushforward a).obj L) (m : M ⟶ (pushforward π).obj L)
open CategoryTheory.Limits

omit [AlgebraicGeometry.IsIntegral Y] in
theorem lift_twice (ha : a ≫ a = 𝟙 X)
    (ra : chain ha α α = (pushforwardId X).inv.app L) :
    chain proj (chain proj m α) α = m := by
  rw [chain_assoc proj ha proj (Category.id_comp π),ra,chain_right_id]

include rat free in
theorem vanishes_after (sq : d ≫ a = b) (sd : d ≫ π = 𝟙 Y)
    (sb : b ≫ π = 𝟙 Y) (i : (Scheme.Modules.pullback b).obj L ≅ M)
    (D : L ⟶ (pushforward d).obj M) (h : chain sb m (alongSection i) = 0) :
    chain sd (chain proj m α) D = 0 := by
  obtain ⟨c,hc⟩ := along_constant rat free i (chain sq α D)
  rw [chain_assoc proj sq sd sb,hc,post_chain,h,zero_comp]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain


import ACSP.CechChainTwice

/-! # Comparing two ways of restricting a product to a section -/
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
    (sq : d ≫ a = v ≫ d) (over : v ≫ q = q) (proj : a ≫ π = π ≫ v)
    (sec : d ≫ π = 𝟙 Y) (u : d ≫ π ≫ v = v)
    (α : L ⟶ (pushforward a).obj L) (β : M ⟶ (pushforward v).obj M)
    (m : M ⟶ (pushforward π).obj L) (D : L ⟶ (pushforward d).obj M)

include rat free over sec in
theorem section_square (eq : chain sq α D = chain rfl D β) :
    chain u (chain proj m α) D = chain u (chain rfl β m) D := by
  have t : (v ≫ d) ≫ π = v := by rw [Category.assoc,sec,Category.comp_id]
  obtain ⟨c,hc⟩ := constant_endomorphism rat free
    (chain sec m D ≫ (pushforwardId Y).hom.app M)
  have scale : chain sec m D = scalarMap q M c ≫ (pushforwardId Y).inv.app M := by
    rw [← hc,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  rw [chain_assoc proj sq u t,eq,← chain_assoc sec rfl (Category.comp_id v) t,
    chain_assoc rfl sec u (Category.id_comp v),scale,pre_chain,chain_left_id,
    ← mid_chain,chain_right_id,scalar_over over β]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain


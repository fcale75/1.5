import ACSP.OddFixedTwice

/-! # Transporting a linearization across a bundle isomorphism -/
namespace ACSP.Inversion.ProjectivePair.Cech.BundleChain
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {k : Type} [Field k] {X Y Z : Scheme.{0}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {r : Z ⟶ Spec (CommRingCat.of k)}
    {L : X.Modules} {M : Y.Modules} {N : Z.Modules}
    {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
set_option maxHeartbeats 1000000

variable {K : X.Modules} {a : X ⟶ X} (i : L ≅ K)
    (j : (pullback a).obj K ≅ K)

def transportIso : (pullback a).obj L ≅ L :=
  ((pullback a).mapIso i ≪≫ j) ≪≫ i.symm

theorem transport_map :
    alongSection (transportIso i j) ≫ (pushforward a).map i.hom = i.hom ≫ alongSection j := by
  rw [transportIso,PointImage.along_post,PointImage.along_pre,Iso.symm_hom,
    Category.assoc,← CategoryTheory.Functor.map_comp,Iso.inv_hom_id,
    CategoryTheory.Functor.map_id,Category.comp_id]

theorem transport_twice (ha : a ≫ a = 𝟙 X)
    (h : chain ha (alongSection j) (alongSection j) = (pushforwardId X).inv.app K) :
    chain ha (alongSection (transportIso i j)) (alongSection (transportIso i j)) =
      (pushforwardId X).inv.app L := by
  apply (cancel_mono ((pushforward (𝟙 X)).map i.hom)).mp
  rw [← post_chain,transport_map,← mid_chain,transport_map,pre_chain,h]
  exact (pushforwardId X).inv.naturality i.hom

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain


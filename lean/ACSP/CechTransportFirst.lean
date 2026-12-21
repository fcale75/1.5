import ACSP.CechTransportIso
import ACSP.CechFirstComposition

/-! # Identification of actions on first cohomology -/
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


variable [CharP k 2] {o : X} {s : X ⟶ X} (D : Atlas X s o)
    (ha : a ≫ p = p) (ac : affineAcyclic L) (bc : affineAcyclic K)

theorem transport_first (x : firstCohomology p D L) :
    pullFirstOver ha D D bc (alongSection j) (firstMap p D i.hom x) =
      firstMap p D i.hom (pullFirstOver ha D D ac (alongSection (transportIso i j)) x) := by
  let b := i.hom ≫ (pushforwardId X).inv.app K
  have e (z : firstCohomology p D L) :
      firstMap p D i.hom z = pullFirstOver (Category.id_comp p) D D bc b z := by
    rw [pullFirstOver_identity,show b ≫ _ = i.hom by
      unfold b
      rw [Category.assoc,Iso.inv_hom_id_app]
      exact Category.comp_id i.hom]
  rw [e,e,pullFirstOver_comp D D D (Category.id_comp p) ha ha (Category.comp_id a),
    pullFirstOver_comp D D D ha (Category.id_comp p) ha (Category.id_comp a)]
  apply congrArg (fun l => pullFirstOver ha D D bc l x)
  change chain (Category.comp_id a) b (alongSection j) =
    chain (Category.id_comp a) (alongSection (transportIso i j)) b
  unfold b
  rw [pre_chain,chain_left_id,← mid_chain,chain_right_id,transport_map]

end
end ACSP.Inversion.ProjectivePair.Cech.BundleChain


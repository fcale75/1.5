import ACSP.OddInitialCohomology

/-! # Identifying the initial pullback with the original bundle -/
namespace ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData
open AlgebraicGeometry CategoryTheory MonObj LocalFrameMap
noncomputable section
open scoped Classical
variable {k : Type} [Field k] {X : Over (Spec (CommRingCat.of k))} [GrpObj X]
    {o : X.left} {s : X.left ⟶ X.left} {L : X.left.Modules}
    {D : Atlas X.left s o}
set_option maxHeartbeats 1200000


open Scheme.Modules

variable [CharP k 2] (L : X.left.Modules) (v : affineAcyclic (bundle L 1))

theorem initial_bundle :
    ∃ i : L ≅ bundle L 1, ∀ x : firstCohomology X.hom D L,
      pullFirstOver (Over.w ((𝟙 X)^(1 : OddIndex).n)) D D v
        (LocalFrameMap.pull (times X 1) L) x = firstMap X.hom D i.hom x := by
  have aux (f : X.left ⟶ X.left) (e : f = 𝟙 _) (hf : f ≫ X.hom = X.hom)
      (van : affineAcyclic ((pullback f).obj L)) :
      ∃ i : L ≅ (pullback f).obj L, ∀ x : firstCohomology X.hom D L,
        pullFirstOver hf D D van (LocalFrameMap.pull f L) x = firstMap X.hom D i.hom x := by
    subst f
    have := identity_unit L
    let b := LocalFrameMap.pull (𝟙 X.left) L ≫
      (pushforwardId X.left).hom.app ((pullback (𝟙 X.left)).obj L)
    have hb : IsIso b := by unfold b; infer_instance
    refine ⟨asIso b, ?_⟩
    change ∀ x, pullFirstOver hf D D van (LocalFrameMap.pull (𝟙 X.left) L) x =
      firstMap X.hom D b x
    exact pullFirstOver_identity D van (LocalFrameMap.pull (𝟙 X.left) L)
  exact aux (times X 1) (by rw [times,OddIndex.n_one,pow_one]; rfl)
    (Over.w ((𝟙 X)^(1 : OddIndex).n)) v

end
end ACSP.Inversion.ProjectivePair.Cech.OddCohomology.OriginData

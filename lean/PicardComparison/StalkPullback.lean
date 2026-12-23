import StalkProducts
import ACSP.LineAtlasPull

/-! # Pulling back a line bundle in either description gives the same class -/
namespace ACSP.Inversion.ProjectivePair.Cech.StalkLines
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
open OAI.NumberTheory.Transcendence
noncomputable section
set_option maxHeartbeats 1100000
variable {X : Scheme.{0}} (L : X.Line) {U V : X.Opens}
variable {Y : Scheme.{0}} (f : Y ⟶ X)
attribute [local instance] LineClassGroup.group

theorem pull_bundle : Nonempty (((Scheme.Modules.pullback f).obj (bundle L)) ≅
    bundle (f.lineMap L)) := by
  obtain ⟨W,u,inside,hu⟩ := charts L
  let T : X → Y.Opens := fun i => f ⁻¹ᵁ W i
  let v : X → Y.Rawˣ := fun i => Units.map f.rawMap.toMonoidHom (u i)
  have hv : ∀ i,(f.lineMap L).RegOn (T i) (v i).val := fun i => (hu i).pull f
  let A := atlas L u hu
  let B := atlas (f.lineMap L) v hv
  refine LineAtlas.iso_of_ratio (A.inverse f) B (fun y => ⟨f y,inside (f y)⟩) ?_
  intro i j S h g
  let a : W i ⊓ W j ≤ W i := inf_le_left
  let b : W i ⊓ W j ≤ W j := inf_le_right
  let r : S ≤ f ⁻¹ᵁ (W i ⊓ W j) := fun _ hx => ⟨h hx,g hx⟩
  let a' : f ⁻¹ᵁ (W i ⊓ W j) ≤ T i := fun _ hx => hx.1
  let b' : f ⁻¹ᵁ (W i ⊓ W j) ≤ T j := fun _ hx => hx.2
  have d : (A.inverse f).ratio (i := i) (j := j) a' b' = B.ratio a' b' := by
    rw [A.inverse_ratio f a b]
    apply Y.germOs_ext
    intro y hy
    apply cancel (v j) y
    have e := congrArg (f.mapOs y) (ratio L u hu a b (f y) hy)
    rw [map_mul] at e
    erw [f.mapOs_germOs] at e
    exact e.trans (ratio (f.lineMap L) v hv a' b' y hy).symm
  have e := congrArg (fun t => Y.presheaf.map (homOfLE r).op t) d
  rw [← (A.inverse f).ratio_res,← B.ratio_res] at e
  exact e

theorem toClasses_natural (P : PicardFunctor) (a : X.Pic) :
    toClasses P Y (f.picMap a) = P.pull f (toClasses P X a) := by
  obtain ⟨L,rfl⟩ := X.pic_surjective a
  rw [Scheme.Hom.picMap_pic, toClasses_pic,toClasses_pic]
  unfold send
  rw [← P.pull_cl f _ (line L)]
  exact ((P.pic Y).iso _ _ _ _).mpr ⟨(pull_bundle L f).some.symm⟩

end
end ACSP.Inversion.ProjectivePair.Cech.StalkLines

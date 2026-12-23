import ACSP.LineAtlasPairing
import ACSP.PicardGroupClasses

/-! # Pullback multiplies the same transition functions on the inverse image cover -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

theorem common (l : locallyFreeOne M) (m : locallyFreeOne N) :
    ∃ W : X → X.Opens, Covers W ∧ Nonempty (LineAtlas M W) ∧ Nonempty (LineAtlas N W) := by
  choose S hs e he using l
  choose T ht f hf using m
  exact ⟨fun x => S x ⊓ T x,fun x => ⟨x,hs x,ht x⟩,
    ⟨⟨_,fun x => PointFrames.frame_restrict (he x) inf_le_left⟩⟩,
    ⟨⟨_,fun x => PointFrames.frame_restrict (hf x) inf_le_right⟩⟩⟩

variable {Y : Scheme.{0}} (f : Y ⟶ X) (A : LineAtlas M W)

def inverse (A : LineAtlas M W) : LineAtlas ((Scheme.Modules.pullback f).obj M) (fun i => f ⁻¹ᵁ W i) where
  e i := LocalFrameMap.pullSection f M _ (A.e i)
  basis i := inverseImage_frame f (A.basis i)

theorem inverse_vector {i : ι} (a : U ≤ W i) :
    (A.inverse f).vector (i := i) (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ W i from fun _ h => a h) =
    LocalFrameMap.pullSection f M U (A.vector a) :=
  (LocalFrameMap.naturality (LocalFrameMap.pull f M) a (A.e i)).symm

theorem inverse_ratio {i j : ι} (a : U ≤ W i) (b : U ≤ W j) :
    (A.inverse f).ratio (i := i) (j := j)
      (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ W i from fun _ h => a h)
      (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ W j from fun _ h => b h) = f.app U (A.ratio a b) := by
  have e := congrArg (LocalFrameMap.pullSection f M U) (A.change a b)
  rw [LocalFrameMap.pull_smul,← A.inverse_vector f a,← A.inverse_vector f b] at e
  unfold ratio
  rw [← e]
  exact (A.inverse f).read_smul _ _

variable {A} {B : LineAtlas N W} {C : LineAtlas L W}

theorem Multiply.inverse (p : Multiply A B C) :
    Multiply (A.inverse f) (B.inverse f) (C.inverse f) := by
  intro i j V h g
  let a : W i ⊓ W j ≤ W i := inf_le_left
  let b : W i ⊓ W j ≤ W j := inf_le_right
  let r : V ≤ f ⁻¹ᵁ (W i ⊓ W j) := fun _ hx => ⟨h hx,g hx⟩
  have d := congrArg (fun t => f.app (W i ⊓ W j) t) (p a b)
  simp only [map_mul,← C.inverse_ratio f a b,← A.inverse_ratio f a b,← B.inverse_ratio f a b] at d
  have u := congrArg (fun t => Y.presheaf.map (homOfLE r).op t) d
  rw [map_mul,← (C.inverse f).ratio_res,← (A.inverse f).ratio_res,
    ← (B.inverse f).ratio_res] at u
  exact u

theorem pull_pairing (l : locallyFreeOne M) (m : locallyFreeOne N) (S : TensorPairing M N L) :
    Nonempty (TensorPairing ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) ((Scheme.Modules.pullback f).obj L)) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩⟩ := common l m
  exact ⟨pairing (A.inverse f) (B.inverse f) ((A.product B S).inverse f)
    (fun y => cov (f y)) (Multiply.inverse f (A.product_ratio B S))⟩

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech

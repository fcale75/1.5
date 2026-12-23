import ACSP.LineAtlasQuotient

/-! # Associativity from a simultaneous trivialization of three factors -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

theorem common_three (l : locallyFreeOne M) (m : locallyFreeOne N) (n : locallyFreeOne L) :
    ∃ W : X → X.Opens, Covers W ∧ Nonempty (LineAtlas M W) ∧
      Nonempty (LineAtlas N W) ∧ Nonempty (LineAtlas L W) := by
  choose S hs e he using l
  choose T ht f hf using m
  choose R hr g hg using n
  exact ⟨fun x => S x ⊓ T x ⊓ R x,fun x => ⟨x,⟨hs x,ht x⟩,hr x⟩,
    ⟨⟨_,fun x => PointFrames.frame_restrict (he x) (inf_le_left.trans inf_le_left)⟩⟩,
    ⟨⟨_,fun x => PointFrames.frame_restrict (hf x) (inf_le_left.trans inf_le_right)⟩⟩,
    ⟨⟨_,fun x => PointFrames.frame_restrict (hg x) inf_le_right⟩⟩⟩

theorem associative {P Q R S : X.Modules}
    (l : locallyFreeOne M) (m : locallyFreeOne N) (n : locallyFreeOne L)
    (a : TensorPairing M N P) (b : TensorPairing P L Q)
    (c : TensorPairing N L R) (d : TensorPairing M R S) : Nonempty (Q ≅ S) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩,⟨C⟩⟩ := common_three l m n
  apply iso_of_ratio ((A.product B a).product C b) (A.product (B.product C c) d) cov
  intro i j U h g
  rw [(A.product B a).product_ratio C b h g,A.product_ratio B a h g,
    A.product_ratio (B.product C c) d h g,B.product_ratio C c h g,mul_assoc]

theorem unit (l : locallyFreeOne M) : Nonempty (TensorPairing M (functions X) M) := by
  obtain ⟨W,cov,⟨A⟩,_⟩ := common l l
  refine ⟨A.pairing (trivial W) A cov ?_⟩
  intro i j U h g
  rw [trivial_ratio,mul_one]

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech

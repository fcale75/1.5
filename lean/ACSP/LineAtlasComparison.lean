import ACSP.LineAtlasPull

/-! # An isomorphism criterion and uniqueness of products -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace LocalFrameMap
noncomputable section
variable {X : Scheme.{0}} {M N L : X.Modules} {U V T : X.Opens}
    {ι : Type} {W : ι → X.Opens}
set_option maxHeartbeats 320000

namespace LineAtlas

def trivial (W : ι → X.Opens) : LineAtlas (functions X) W where
  e i := constantOne (W i)
  basis i := functions_frame (W i)

theorem trivial_vector {i : ι} (a : U ≤ W i) :
    (trivial W).vector a = constantOne U :=
  map_one (X.presheaf.map (homOfLE a).op).hom

theorem trivial_ratio {i j : ι} (a : U ≤ W i) (b : U ≤ W j) :
    (trivial W).ratio a b = 1 := by
  unfold ratio
  rw [trivial_vector a,← trivial_vector b]
  simpa only [one_smul] using (trivial W).read_smul b 1

theorem iso_of_ratio (A : LineAtlas M W) (B : LineAtlas N W) (cov : Covers W)
    (eq : ∀ {i j : ι} {U : X.Opens} (a : U ≤ W i) (b : U ≤ W j),
      A.ratio a b = B.ratio a b) : Nonempty (M ≅ N) := by
  have p : Multiply A (trivial W) B := by
    intro i j U a b
    rw [trivial_ratio,mul_one,eq a b]
  have q : Multiply B (trivial W) B := by
    intro i j U a b
    rw [trivial_ratio,mul_one]
  have line : locallyFreeOne (functions X) := fun x => ⟨⊤,by trivial,_,functions_frame _⟩
  exact ⟨(A.pairing _ _ cov p).cancelRight (B.pairing _ _ cov q) line⟩

theorem product_unique {P : X.Modules} (l : locallyFreeOne M) (m : locallyFreeOne N)
    (S : TensorPairing M N L) (R : TensorPairing M N P) : Nonempty (L ≅ P) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩⟩ := common l m
  apply iso_of_ratio (A.product B S) (A.product B R) cov
  intro i j U a b
  exact (A.product_ratio B S a b).trans (A.product_ratio B R a b).symm

theorem swap (l : locallyFreeOne M) (m : locallyFreeOne N) (S : TensorPairing M N L) :
    Nonempty (TensorPairing N M L) := by
  obtain ⟨W,cov,⟨A⟩,⟨B⟩⟩ := common l m
  refine ⟨B.pairing A (A.product B S) cov ?_⟩
  intro i j U a b
  rw [A.product_ratio B S a b,mul_comm]

end LineAtlas
end
end ACSP.Inversion.ProjectivePair.Cech

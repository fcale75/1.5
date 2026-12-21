import ACSP.LineFrameTensorClass
import ACSP.PointGermLocal

/-! # Pulling local frames back along a morphism acting on the given points -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k P : Type} [Field k] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1200000
open LocalFrameMap RationalValue

namespace PointFrames
variable (B : PointFrames p r L)
variable (f : X ⟶ X) (σ : P → P) (h : ∀ x, r x ≫ f = r (σ x))

include h in
theorem preimage_mem (x : P) (hx : origin (r (σ x)) ∈ U) : origin (r x) ∈ f ⁻¹ᵁ U := by
  change origin (r x ≫ f) ∈ U
  rwa [h]

def pulled (h : ∀ x, r x ≫ f = r (σ x)) :
    PointFrames p r ((Scheme.Modules.pullback f).obj L) where
  rat := B.rat
  cover := B.cover
  free := by
    intro z
    obtain ⟨W,hz,t,ht⟩ := B.free (f z)
    exact ⟨f ⁻¹ᵁ W,hz,_,inverseImage_frame f ht⟩
  frame x := ⟨_,preimage_mem f σ h x (B.frame (σ x)).mem,_,
    inverseImage_frame f (B.frame (σ x)).frame⟩

theorem pull_restrict (i : V ≤ U) (t : Γ(L,U)) :
    LocalFrameMap.res _ (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hz => i hz)
      (LocalFrameMap.pullSection f L U t) =
      LocalFrameMap.pullSection f L V (LocalFrameMap.res L i t) :=
  (naturality (LocalFrameMap.pull f L) i t).symm

theorem value_preimage (x : P) (hx : origin (r (σ x)) ∈ U) (a : Γ(X,U)) :
    value (r x) (preimage_mem f σ h x hx) (f.app U a) = value (r (σ x)) hx a := by
  refine (PointGerm.pull_value f (r x) a (preimage_mem f σ h x hx)).trans ?_
  have e (z : Spec (CommRingCat.of k) ⟶ X) (hz : z = r (σ x)) (m : origin z ∈ U) :
      value z m a = value (r (σ x)) hx a := by subst z; rfl
  exact e _ (h x) _

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

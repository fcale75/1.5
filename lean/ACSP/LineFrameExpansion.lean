import ACSP.LinePointEquiv
import ACSP.LineTensorTransport

/-! # Expansion in a frame on a common neighbourhood of a point -/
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

theorem ev_restrict (x : P) (j : V ≤ U) (h : origin (r x) ∈ V) (s : Γ(L,U)) :
    B.ev x h (LocalFrameMap.res L j s) = B.ev x (j h) s :=
  B.ev_res x j h s

theorem ev_basis (x : P) : B.ev x (B.frame x).mem (B.frame x).t = 1 := by
  exact ((B.frame x).read_eq (B.frame x).mem _ 1 (one_smul _ _)).trans (map_one _)

theorem expansion (x : P) (h : origin (r x) ∈ V) (j : V ≤ U) (l : V ≤ (B.frame x).dom)
    (s : Γ(L,U)) :
    ∃ a : Γ(X,V), LocalFrameMap.res L j s = a • LocalFrameMap.res L l (B.frame x).t ∧
      value (r x) h a = B.ev x (j h) s := by
  obtain ⟨a,ha⟩ := ((B.frame x).frame V l).2 (LocalFrameMap.res L j s)
  refine ⟨a,ha.symm,?_⟩
  rw [← B.ev_restrict x j h,← ha,B.ev_mul,B.ev_restrict,B.ev_basis,mul_one]

theorem frame_restrict {s : Γ(L,U)} (hs : LocalFrameMap.FrameOn L U s) (j : V ≤ U) :
    LocalFrameMap.FrameOn L V (LocalFrameMap.res L j s) := by
  intro W i
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice]
  exact hs W _

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

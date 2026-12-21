import ACSP.LineFrameTensorValue

/-! # Dividing by a section with a simple zero

The local hypothesis only concerns the degree-one bundle at the origin.
Trivialize the other factor and use the same division in every degree. -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit LocalFrameMap RationalValue
noncomputable section
variable {k P : Type} [Field k] [Zero P] {X : Scheme.{0}} {U V : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} {r : P → (Spec (CommRingCat.of k) ⟶ X)}
    {M N L : X.Modules}
set_option maxHeartbeats 1800000

namespace PointFrames

variable (A : PointFrames p r M) (D : PointFrames p r N) (B : PointFrames p r L)
    (T : TensorPairing M N L) (u : Sections p N ⊤)

def ZeroLocus : Prop :=
  D.ev 0 (U := ⊤) trivial u = 0 ∧
  ∀ x : P, x ≠ 0 → D.ev x (U := ⊤) trivial u ≠ 0

def DividesAtZero : Prop :=
  ∀ (W : X.Opens) (h : origin (r 0) ∈ W) (s : Sections p N W), D.ev 0 h s = 0 →
    ∃ V : X.Opens, ∃ i : V ≤ W, origin (r 0) ∈ V ∧ ∃ a : Γ(X,V),
      LocalFrameMap.res N i s = a • LocalFrameMap.res N le_top u

include A in
theorem divide_local (simple : D.DividesAtZero u) (s : Sections p L ⊤)
    (van : B.ev 0 (U := ⊤) trivial s = 0) :
    ∃ V : X.Opens, origin (r 0) ∈ V ∧ ∃ t : Sections p M V,
      LocalFrameMap.res L le_top s = T.mul V t (LocalFrameMap.res N le_top u) := by
  let W := (A.frame 0).dom ⊓ (D.frame 0).dom
  have h : origin (r 0) ∈ W := ⟨(A.frame 0).mem,(D.frame 0).mem⟩
  let m := LocalFrameMap.res M (inf_le_left : W ≤ _) (A.frame 0).t
  let n := LocalFrameMap.res N (inf_le_right : W ≤ _) (D.frame 0).t
  have fr : LocalFrameMap.FrameOn L W (T.mul W m n) :=
    product_frame T (frame_restrict (A.frame 0).frame _) (frame_restrict (D.frame 0).frame _)
  obtain ⟨a,ha⟩ := (fr W le_rfl).2 (LocalFrameMap.res L le_top s)
  have eq : T.mul W m (a • n) = LocalFrameMap.res L le_top s := by
    rw [map_smul]
    change a • L.presheaf.map (𝟙 (Opposite.op W)) (T.mul W m n) = LocalFrameMap.res L le_top s at ha
    rw [L.presheaf.map_id] at ha
    exact ha
  have z : D.ev 0 h (a • n) = 0 := by
    have e := congrArg (B.ev 0 h) eq
    rw [B.ev_tensor A D T,B.ev_restrict,van,show A.ev 0 h m = 1 by
      unfold m; rw [A.ev_restrict,A.ev_basis],one_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (Units.ne_zero _)
  obtain ⟨V,i,hv,b,hb⟩ := simple W h _ z
  refine ⟨V,hv,b • LocalFrameMap.res M i m,?_⟩
  have e := T.natural i m (a • n)
  rw [eq,hb,map_smul (T.mul V _)] at e
  have twice : LocalFrameMap.res L i (LocalFrameMap.res L le_top s) = LocalFrameMap.res L le_top s := by
    unfold LocalFrameMap.res
    rw [SectionProduct.restrict_twice]
  rw [twice] at e
  rw [map_smul,LinearMap.smul_apply]
  exact e.symm

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

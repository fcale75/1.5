import ACSP.LineFrameTensorBasis

/-! # Evaluating a tensor product in arbitrary fibre coordinates -/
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
variable (A : PointFrames p r M) (D : PointFrames p r N) (T : TensorPairing M N L)

theorem tensorScalar_on (x : P) (hx : origin (r x) ∈ V)
    (j : V ≤ (A.frame x).dom) (l : V ≤ (D.frame x).dom) :
    B.ev x hx (T.mul V (LocalFrameMap.res M j (A.frame x).t)
      (LocalFrameMap.res N l (D.frame x).t)) = (B.tensorScalar A D T x).val := by
  let i : V ≤ (A.frame x).dom ⊓ (D.frame x).dom := le_inf j l
  refine Eq.trans ?_ (B.ev_restrict x i hx (T.mul _
    (LocalFrameMap.res M inf_le_left (A.frame x).t)
    (LocalFrameMap.res N inf_le_right (D.frame x).t)))
  rw [← T.natural]
  unfold LocalFrameMap.res
  rw [SectionProduct.restrict_twice,SectionProduct.restrict_twice]

theorem ev_tensor (x : P) (hx : origin (r x) ∈ U) (s : Γ(M,U)) (t : Γ(N,U)) :
    B.ev x hx (T.mul U s t) =
      A.ev x hx s * D.ev x hx t * (B.tensorScalar A D T x).val := by
  let W := U ⊓ ((A.frame x).dom ⊓ (D.frame x).dom)
  let i : W ≤ U := inf_le_left
  let j : W ≤ (A.frame x).dom := inf_le_right.trans inf_le_left
  let l : W ≤ (D.frame x).dom := inf_le_right.trans inf_le_right
  have h : origin (r x) ∈ W := ⟨hx,(A.frame x).mem,(D.frame x).mem⟩
  obtain ⟨a,ha,ea⟩ := A.expansion x h i j s
  obtain ⟨b,hb,eb⟩ := D.expansion x h i l t
  rw [← B.ev_restrict x i h,← T.natural,ha,hb,map_smul (T.mul W),LinearMap.smul_apply,map_smul (T.mul W _),
    B.ev_mul,B.ev_mul,ea,eb,B.tensorScalar_on A D T,mul_assoc]

end PointFrames
end
end ACSP.Inversion.ProjectivePair.Cech

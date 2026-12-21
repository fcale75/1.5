import ACSP.LinePointFrame

/-! # Evaluation at a point is linear and respects the action of regular functions -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ACSP.Arithmetic.HamiltonSplit
noncomputable section
variable {k : Type} [Field k] {X : Scheme.{0}} {U V W : X.Opens}
    {p : X ⟶ Spec (CommRingCat.of k)} (x : Spec (CommRingCat.of k) ⟶ X)
set_option maxHeartbeats 1200000

open LocalFrameMap RationalValue
variable {L : X.Modules}

namespace PointFrame
variable {x} (B : PointFrame L (origin x))

theorem read_add (hx : origin x ∈ U) (s t : Γ(L,U)) :
    B.read hx (s+t) = B.read hx s + B.read hx t := by
  refine (B.read_eq hx _ (B.coefficient s + B.coefficient t) ?_).trans (map_add _ _ _)
  rw [add_smul,B.expand,B.expand,map_add]

theorem read_mul (hx : origin x ∈ U) (a : Γ(X,U)) (s : Γ(L,U)) :
    B.read hx (a • s) = value x hx a * B.read hx s := by
  let i : U ⊓ B.dom ≤ U := inf_le_left
  let h : origin x ∈ U ⊓ B.dom := ⟨hx,B.mem⟩
  refine (B.read_eq hx _ (X.presheaf.map (homOfLE i).op a * B.coefficient s) ?_).trans ?_
  · rw [mul_smul,B.expand]
    exact (L.map_smul _ _ _).symm
  · rw [map_mul,restrict_value x i h]
    rfl

def eval (rat : x ≫ p = 𝟙 _) (hx : origin x ∈ U) : Sections p L U →ₗ[k] k where
  toFun := B.read hx
  map_add' := B.read_add hx
  map_smul' c s := by
    change B.read hx (scalars p U c • s) = c * B.read hx s
    rw [B.read_mul,RationalValue.constant x rat]

theorem eval_res (rat : x ≫ p = 𝟙 _) (h : V ≤ U) (hx : origin x ∈ V)
    (s : Sections p L U) :
    B.eval rat hx (restrict p L h s) = B.eval rat (h hx) s := B.read_res h hx s

theorem eval_nonzero (rat : x ≫ p = 𝟙 _) (hx : origin x ∈ U) (s : Sections p L U) :
    B.eval rat hx s ≠ 0 ↔ GeneratesNear L (origin x) s := B.read_nonzero hx s

end PointFrame
end
end ACSP.Inversion.ProjectivePair.Cech

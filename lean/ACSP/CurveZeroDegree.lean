import ACSP.GeometricDegreeLaws

/-! # The constant endomorphism has degree zero in positive dimension -/
namespace ACSP.CurveDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical TensorProduct
variable {k : Type} [Field k] [IsAlgClosed k]
set_option maxHeartbeats 2400000
open MonObj Inversion Inversion.ProjectivePair.Cech LocalFrameMap PicardSystem Index

open FiniteDegree
variable {E : Over (Spec (CommRingCat.of k))} [GrpObj E]
    [IsProper E.hom] [AlgebraicGeometry.IsIntegral E.left]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

theorem zero_degree (hd : numericalDimension E = 1) :
    degree (1 : E ⟶ E).left = 0 := by
  by_contra h
  have sur := (of_nonzero h).2.2.1
  have : Subsingleton E.left := by
    constructor
    intro x y
    obtain ⟨u,rfl⟩ := (1 : E ⟶ E).left.surjective x
    obtain ⟨v,rfl⟩ := (1 : E ⟶ E).left.surjective y
    have e : (1 : E ⟶ E) = toBase E ≫ (1 : pt ⟶ E) := (comp_one _).symm
    rw [e,Over.comp_left,Scheme.Hom.comp_apply,Scheme.Hom.comp_apply]
    have : Subsingleton (pt).left :=
      inferInstanceAs (Subsingleton (Spec (CommRingCat.of k)))
    exact congrArg (fun z => (1 : pt ⟶ E).left z) (Subsingleton.elim _ _)
  have hz : Order.krullDim E.left = 0 := Order.krullDim_eq_zero
  rw [dimension_eq,hd] at hz
  norm_num at hz

omit [IsAlgClosed k] [IsProper E.hom] in
theorem inverse_degree :
    degree ((𝟙 E)⁻¹ : E ⟶ E).left = 1 := by
  have e : (𝟙 E)⁻¹ ≫ (𝟙 E)⁻¹ = 𝟙 E := by
    rw [GrpObj.comp_inv,Category.comp_id,inv_inv]
  have : IsIso ((𝟙 E)⁻¹ : E ⟶ E).left :=
    ⟨_,congrArg Over.Hom.left e,congrArg Over.Hom.left e⟩
  exact degree_iso _

end
end ACSP.CurveDegree

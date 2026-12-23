import ACSP.DiagonalFiniteDegree

/-! # Degree of a diagonal endomorphism, allowing nonfinite entries -/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
open MonoidalCategory CartesianMonoidalCategory MonObj
open Inversion.ProjectivePair.Cech
variable {k : Type} [Field k] {X P : Over (Spec (CommRingCat.of k))}
variable {J : Type} (p : J → (P ⟶ X))
    (lim : IsLimit (Fan.mk (f := fun _ : J => X) P p))
variable [IsAlgClosed k] [GrpObj X] [IsProper X.hom] [IsProper P.hom]
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral P.left]

omit [IsAlgClosed k] [AlgebraicGeometry.IsIntegral X.left]
    [AlgebraicGeometry.IsIntegral P.left] in
theorem finite_axis (i : J) : IsFinite (axis p lim i).left := by
  have := proper_map (p i)
  have : IsFinite ((axis p lim i).left ≫ (p i).left) := by
    rw [← Over.comp_left,axis_proj,ite_eq_left rfl,Over.id_left]
    infer_instance
  exact IsFinite.of_comp (axis p lim i).left (p i).left

include lim in
theorem diagonal_degree [Fintype J] (g : J → (X ⟶ X)) [∀ i, IsMonHom (g i)]
    (f : P ⟶ P) (hf : ∀ i, f ≫ p i = p i ≫ g i) :
    degree f.left = ∏ i, degree (g i).left := by
  by_cases fin : ∀ i, IsFinite (g i).left
  · obtain ⟨u,_,_,_,d,h⟩ := partial_degree p lim g fin Finset.univ
    have e : f = u := by
      apply Fan.IsLimit.hom_ext lim
      intro i
      change f ≫ p i = u ≫ p i
      rw [hf,h,ite_eq_left (Finset.mem_univ i)]
    rwa [e]
  push Not at fin
  obtain ⟨i,hi⟩ := fin
  have zi : degree (g i).left = 0 := by
    by_contra ne
    exact hi (of_nonzero ne).1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) zi]
  by_contra ne
  have := (of_nonzero ne).1
  have := finite_axis p lim i
  have : IsFinite ((g i).left ≫ (axis p lim i).left) := by
    rw [← Over.comp_left,← restrict_axis p lim g f hf i,Over.comp_left]
    infer_instance
  exact hi (IsFinite.of_comp (g i).left (axis p lim i).left)

end
end ACSP.FiniteDegree

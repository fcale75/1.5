import ACSP.OneCoordinateMap

/-! # Degree of a product of finite group endomorphisms -/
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

theorem step_degree (i : J) (g : X ⟶ X) [IsMonHom g] [IsFinite g.left] :
    IsFinite (step p lim i g).left ∧ Flat (step p lim i g).left ∧
    Surjective (step p lim i g).left ∧ degree (step p lim i g).left = degree g.left := by
  have := onto rfl g
  have := group_flat g
  have sq : IsPullback (p i).left (step p lim i g).left g.left (p i).left :=
    (step_square p lim i g).map (Over.forget _)
  have : IsFinite (step p lim i g).left := MorphismProperty.of_isPullback sq inferInstance
  have : Flat (step p lim i g).left := MorphismProperty.of_isPullback sq inferInstance
  have : Surjective (step p lim i g).left := MorphismProperty.of_isPullback sq inferInstance
  have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let t := Classical.arbitrary P.left
  exact ⟨‹_›,‹_›,‹_›,(degree_eq _ t).trans (rank_pullback sq t).symm⟩

include lim in
theorem partial_degree (g : J → (X ⟶ X)) [∀ i, IsMonHom (g i)]
    (fin : ∀ i, IsFinite (g i).left) (s : Finset J) :
    ∃ f : P ⟶ P, IsFinite f.left ∧ Flat f.left ∧ Surjective f.left ∧
      degree f.left = ∏ i ∈ s, degree (g i).left ∧
      ∀ j, f ≫ p j = if j ∈ s then p j ≫ g j else p j := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨𝟙 P,?_,?_,?_,?_,?_⟩
    · rw [Over.id_left]; infer_instance
    · rw [Over.id_left]; infer_instance
    · rw [Over.id_left]; infer_instance
    · rw [Over.id_left,degree_iso,Finset.prod_empty]
    · simp
  | @insert i s hi ih =>
    obtain ⟨f,finf,flats,sur,deg,h⟩ := ih
    have := fin i
    obtain ⟨fini,flati,suri,di⟩ := step_degree p lim i (g i)
    have : IsLocallyNoetherian P.left := LocallyOfFiniteType.isLocallyNoetherian P.hom
    refine ⟨step p lim i (g i) ≫ f,?_,?_,?_,?_,?_⟩
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left]; infer_instance
    · rw [Over.comp_left,tower,di,deg,Finset.prod_insert hi]
    intro j
    rw [Category.assoc,h]
    by_cases e : j = i
    · subst j
      rw [ite_eq_right hi,step_proj,ite_eq_left rfl,ite_eq_left (Finset.mem_insert_self _ _)]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj,← Category.assoc,step_proj,ite_eq_right e,
        ite_eq_left (Finset.mem_insert_of_mem hj)]
    rw [ite_eq_right hj,step_proj,ite_eq_right e,ite_eq_right (by simp [e,hj])]

end
end ACSP.FiniteDegree

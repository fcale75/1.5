import ACSP.IsogenyDegreeTower

/-! # Changing one coordinate in a product is a base change -/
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

def step (i : J) (g : X ⟶ X) : P ⟶ P :=
  Fan.IsLimit.lift lim (fun j => if j = i then p i ≫ g else p j)

theorem step_proj (i j : J) (g : X ⟶ X) :
    step p lim i g ≫ p j = if j = i then p i ≫ g else p j :=
  Fan.IsLimit.fac lim _ j

theorem step_square (i : J) (g : X ⟶ X) : IsPullback (p i) (step p lim i g) g (p i) := by
  refine IsPullback.mk' (by rw [step_proj,ite_eq_left rfl]) ?_ ?_
  · intro T a b e h
    apply Fan.IsLimit.hom_ext lim
    intro j
    by_cases eq : j = i
    · subst j
      exact e
    change a ≫ p j = b ≫ p j
    have t := congrArg (fun u => u ≫ p j) h
    simpa only [Category.assoc,step_proj,ite_eq_right eq] using t
  · intro T a b e
    let c : J → (T ⟶ X) := fun j => if j = i then a else b ≫ p j
    let l := Fan.IsLimit.lift lim c
    have h (j) : l ≫ p j = c j := Fan.IsLimit.fac lim c j
    refine ⟨l,(h i).trans (ite_eq_left rfl),?_⟩
    apply Fan.IsLimit.hom_ext lim
    intro j
    change (l ≫ step p lim i g) ≫ p j = b ≫ p j
    rw [Category.assoc,step_proj]
    by_cases eq : j = i
    · subst j
      rw [ite_eq_left rfl,← Category.assoc,h]
      exact (congrArg (· ≫ g) (ite_eq_left rfl : c i = a)).trans e
    rw [ite_eq_right eq,h]
    exact ite_eq_right eq

variable [GrpObj X]

def axis (i : J) : X ⟶ P :=
  Fan.IsLimit.lift lim (fun j => if j = i then 𝟙 X else 1)

theorem axis_proj (i j : J) : axis p lim i ≫ p j = if j = i then 𝟙 X else 1 :=
  Fan.IsLimit.fac lim _ j

theorem restrict_axis (g : J → (X ⟶ X)) [∀ j, IsMonHom (g j)] (f : P ⟶ P)
    (h : ∀ j, f ≫ p j = p j ≫ g j) (i : J) :
    axis p lim i ≫ f = g i ≫ axis p lim i := by
  apply Fan.IsLimit.hom_ext lim
  intro j
  change (axis p lim i ≫ f) ≫ p j = (g i ≫ axis p lim i) ≫ p j
  rw [Category.assoc,h,← Category.assoc,axis_proj,Category.assoc,axis_proj]
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl,Category.comp_id,Category.id_comp]
  rw [ite_eq_right e,one_comp,comp_one]

end
end ACSP.FiniteDegree

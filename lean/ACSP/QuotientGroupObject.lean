import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # Group laws on a quotient

Suppose the multiplication and inverse factor through a cover. The group
identities then follow by cancellation on the cover and its third power.
-/
namespace ACSP.QuotientGroup
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
variable {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {Y X : C} [GrpObj Y] (f : Y ⟶ X) (m : X ⊗ X ⟶ X) (i : X ⟶ X)
    (mul : (f ⊗ₘ f) ≫ m = μ[Y] ≫ f) (neg : f ≫ i = ι[Y] ≫ f)
set_option maxHeartbeats 1100000

include mul in
theorem mul_on_lifts {T : C} (a b : T ⟶ Y) :
    lift (a ≫ f) (b ≫ f) ≫ m = (a * b) ≫ f := by
  rw [← lift_map,Category.assoc,mul,Hom.mul_def,Category.assoc]

variable [Epi f] [Epi ((f ⊗ₘ f) ⊗ₘ f)]

include mul neg in
@[instance_reducible]
def group : GrpObj X where
  one := η[Y] ≫ f
  mul := m
  inv := i
  one_mul := by
    apply (cancel_epi (λ_ X).inv).mp
    apply (cancel_epi f).mp
    have h : f ≫ (λ_ X).inv = lift (toUnit Y) f := by ext; simp
    rw [← Category.assoc,h,← Category.assoc,lift_whiskerRight,leftUnitor_hom,leftUnitor_inv_snd,Category.comp_id]
    have e := mul_on_lifts f m mul (1 : Y ⟶ Y) (𝟙 Y)
    rw [_root_.one_mul] at e
    simpa only [Category.id_comp,Hom.one_def,Category.assoc] using e
  mul_one := by
    apply (cancel_epi (ρ_ X).inv).mp
    apply (cancel_epi f).mp
    have h : f ≫ (ρ_ X).inv = lift f (toUnit Y) := by ext; simp
    rw [← Category.assoc,h,← Category.assoc,lift_whiskerLeft,rightUnitor_hom,rightUnitor_inv_fst,Category.comp_id]
    have e := mul_on_lifts f m mul (𝟙 Y) (1 : Y ⟶ Y)
    rw [_root_.mul_one] at e
    simpa only [Category.id_comp,Hom.one_def,Category.assoc] using e
  mul_assoc := by
    apply (cancel_epi ((f ⊗ₘ f) ⊗ₘ f)).mp
    let a := fst (Y ⊗ Y) Y ≫ fst Y Y
    let b := fst (Y ⊗ Y) Y ≫ snd Y Y
    let c := snd (Y ⊗ Y) Y
    have h : (f ⊗ₘ f) ⊗ₘ f = lift (lift (a ≫ f) (b ≫ f)) (c ≫ f) := by
      ext <;> simp [a,b,c]
    rw [h,← Category.assoc,lift_whiskerRight,lift_lift_associator_hom_assoc,
      lift_whiskerLeft_assoc,mul_on_lifts f m mul,mul_on_lifts f m mul,
      mul_on_lifts f m mul,mul_on_lifts f m mul,_root_.mul_assoc]
  left_inv := by
    apply (cancel_epi f).mp
    rw [← Category.assoc,comp_lift,neg,Category.comp_id,← Category.assoc f (toUnit X),
      comp_toUnit]
    simpa only [Category.id_comp,GrpObj.inv_eq_inv,inv_mul_cancel,Hom.one_def,
      Category.assoc] using mul_on_lifts f m mul ((𝟙 Y)⁻¹) (𝟙 Y)
  right_inv := by
    apply (cancel_epi f).mp
    rw [← Category.assoc,comp_lift,neg,Category.comp_id,← Category.assoc f (toUnit X),
      comp_toUnit]
    simpa only [Category.id_comp,GrpObj.inv_eq_inv,mul_inv_cancel,Hom.one_def,
      Category.assoc] using mul_on_lifts f m mul (𝟙 Y) ((𝟙 Y)⁻¹)

theorem quotient_hom : letI := group f m i mul neg; IsMonHom f := by
  let _ := group f m i mul neg
  exact ⟨rfl,mul.symm⟩

end
end ACSP.QuotientGroup

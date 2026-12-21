import ACSP.ThetaPolarizationLabels

/-! # The scheme kernel of n times a homomorphism is a subgroup

Work in an arbitrary cartesian monoidal category with equalizers.
Commutativity of the source suffices.
-/
namespace ACSP.Inversion.PowerKernel
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
noncomputable section
variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C] [HasEqualizers C]
    {X Y : C} [GrpObj X] [IsCommMonObj X] [GrpObj Y] (φ : X ⟶ Y) [IsMonHom φ] (n : ℕ)
local notation "K" => equalizer (φ^n) (1 : X ⟶ Y)
local notation "j" => equalizer.ι (φ^n) (1 : X ⟶ Y)

omit [IsCommMonObj X] [IsMonHom φ] [BraidedCategory C] [GrpObj X] in
theorem killed : j ≫ (φ^n) = 1 :=
  (equalizer.condition (φ^n) _).trans (comp_one _)

omit [IsCommMonObj X] [BraidedCategory C] in
theorem killed_power : (j^n) ≫ φ = 1 := by
  rw [pow_comp,← comp_pow,killed]

omit [IsCommMonObj X] in
def identity : 𝟙_ C ⟶ K :=
  equalizer.lift (1 : 𝟙_ C ⟶ X) (by rw [comp_pow,one_comp,one_pow,comp_one])

def product : K ⊗ K ⟶ K :=
  equalizer.lift ((fst K K ≫ j) * (snd K K ≫ j)) (by
    rw [comp_pow,← pow_comp,mul_pow,mul_comp,← comp_pow,← comp_pow,Category.assoc,
      Category.assoc,killed_power,comp_one,comp_one,comp_one,_root_.one_mul])

omit [IsCommMonObj X] in
def inverse : K ⟶ K :=
  equalizer.lift (j⁻¹) (by
    rw [comp_pow,GrpObj.inv_comp,inv_pow,← comp_pow,killed,inv_one,comp_one])

@[instance_reducible]
def group : GrpObj K where
  one := identity φ n
  mul := product φ n
  inv := inverse φ n
  one_mul := by
    apply (cancel_mono j).mp
    simp only [identity,product,Category.assoc,equalizer.lift_ι,comp_mul,
      whiskerRight_fst_assoc,
      whiskerRight_snd_assoc,equalizer.lift_ι,comp_one,_root_.one_mul,leftUnitor_hom]
  mul_one := by
    apply (cancel_mono j).mp
    simp only [identity,product,Category.assoc,equalizer.lift_ι,comp_mul,
      whiskerLeft_fst_assoc,
      whiskerLeft_snd_assoc,equalizer.lift_ι,comp_one,_root_.mul_one,rightUnitor_hom]
  mul_assoc := by
    apply (cancel_mono j).mp
    simp only [product,Category.assoc,equalizer.lift_ι,comp_mul,whiskerRight_fst_assoc,
      whiskerRight_snd_assoc,whiskerLeft_fst_assoc,whiskerLeft_snd_assoc,
      associator_hom_fst_assoc,associator_hom_snd_fst_assoc,associator_hom_snd_snd_assoc,
      _root_.mul_assoc]
  left_inv := by
    apply (cancel_mono j).mp
    simp only [identity,product,inverse,Category.assoc,equalizer.lift_ι,comp_mul,
      lift_fst_assoc,lift_snd_assoc,Category.id_comp,comp_one,inv_mul_cancel]
  right_inv := by
    apply (cancel_mono j).mp
    simp only [identity,product,inverse,Category.assoc,equalizer.lift_ι,comp_mul,
      lift_fst_assoc,lift_snd_assoc,Category.id_comp,comp_one,mul_inv_cancel]

theorem inclusion_hom : letI := group φ n; IsMonHom j := by
  let _ := group φ n
  constructor
  · change identity φ n ≫ j = η[X]
    rw [identity,equalizer.lift_ι,Hom.one_def,toUnit_unit,Category.id_comp]
  · change product φ n ≫ j = (j ⊗ₘ j) ≫ μ[X]
    rw [product,equalizer.lift_ι,Hom.mul_def]
    congr 1
    ext <;> simp

end
end ACSP.Inversion.PowerKernel

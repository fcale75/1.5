import ACSP.ComplexStructureBracket

/-! # The linearized PEL equations are stable under the bracket with J -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
variable (L : RealStructures a d)
variable (S : Type) [CommRing S] [Algebra ℝ S] [Algebra ℚ S] [IsScalarTower ℚ ℝ S]
local notation "Z" => S ⊗[ℝ] ℂ
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "BS" => LinearMap.BilinForm.baseChange S (pairing δ (diagonalForm a d))
local notation "base" => (IsScalarTower.toAlgHom ℚ ℝ S)

def pelTangent :
    Submodule S (Module.End S (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))) where
  carrier := {X | (∀ z x, X (fieldAction S z x) = fieldAction S z (X x)) ∧
    ∃ c : S, ∀ x y, BS (X x) y + BS x (X y) = c * BS x y}
  zero_mem' := by
    refine ⟨fun z x => by simp,0,fun x y => by simp⟩
  add_mem' := by
    rintro X Y ⟨cm,c,h⟩ ⟨dn,e,k⟩
    refine ⟨?_,c+e,?_⟩
    · intro z x
      simp only [LinearMap.add_apply,cm,dn,map_add]
    intro x y
    simp only [LinearMap.add_apply,map_add,add_mul]
    rw [add_add_add_comm,h,k]
  smul_mem' := by
    rintro t X ⟨cm,c,h⟩
    refine ⟨?_,t*c,?_⟩
    · intro z x
      simp only [LinearMap.smul_apply,cm,map_smul]
    intro x y
    simp only [LinearMap.smul_apply,map_smul,smul_eq_mul]
    rw [← mul_add,h,mul_assoc]

theorem structure_bracket (X : Module.End S (M)) (hX : X ∈ pelTangent (a := a) d S) :
    (structureOver d L S).toLinearMap * X - X * (structureOver d L S).toLinearMap ∈
      pelTangent (a := a) d S := by
  obtain ⟨cm,c,h⟩ := hX
  refine ⟨?_,0,?_⟩
  · intro z x
    simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearEquiv.coe_coe,cm,
      structureOver_commute,map_sub]
  intro x y
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearEquiv.coe_coe,map_sub,zero_mul]
  have e := h (structureOver d L S x) y
  rw [structureOver_skew d L S x y] at e
  rw [structureOver_skew d L S (X x) y,show BS x (structureOver d L S (X y)) = -BS (structureOver d L S x) (X y) by rw [structureOver_skew,neg_neg]]
  linear_combination -e - h x (structureOver d L S y)

end
end ACSP.Picard.Sim.PEL


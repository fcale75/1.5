import ACSP.PELRealConjugation

/-! # Complex multiplication on the polarized real vector space -/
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
local instance hodgeField : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable (L : RealStructures a d)

def complexScalar (z : ℂ) : Module.End ℝ (T) :=
  z.re • LinearMap.id + z.im • L.property.1.mk' L.val

theorem complexScalar_apply (z : ℂ) (x : T) :
    complexScalar d L z x = z.re • x + z.im • L.val x := rfl

theorem complexScalar_one (x : T) : complexScalar d L 1 x = x := by
  simp [complexScalar_apply]

theorem complexScalar_i (x : T) : complexScalar d L ι x = L.val x := by
  simp [complexScalar_apply]

theorem complexScalar_mul (z w : ℂ) (x : T) :
    complexScalar d L (z*w) x = complexScalar d L z (complexScalar d L w x) := by
  simp only [complexScalar_apply,Complex.mul_re,Complex.mul_im,L.property.1.map_add,
    L.property.1.map_smul,L.property.2.2.1,smul_add,mul_smul,sub_smul,add_smul,smul_neg]
  abel

def scalarAut (z : ℂˣ) : (T) ≃ₗ[ℝ] (T) :=
  LinearEquiv.ofLinearMap (complexScalar d L z.val) (complexScalar d L (z⁻¹).val)
    (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply,← complexScalar_mul,Units.mul_inv,complexScalar_one]; rfl)
    (by apply LinearMap.ext; intro x; rw [LinearMap.comp_apply,← complexScalar_mul,Units.inv_mul,complexScalar_one]; rfl)

theorem complexScalar_commute (z : ℂ) (b : E) (x : T) :
    complexScalar d L z (act b x) = act b (complexScalar d L z x) := by
  rw [complexScalar_apply,complexScalar_apply,L.property.2.1,map_add,map_smul,map_smul]

theorem structure_skew (x y : T) : B (L.val x) y = -B x (L.val y) := by
  have eq := L.property.2.2.2.1 x (L.val y)
  rw [L.property.2.2.1,map_neg,neg_eq_iff_eq_neg] at eq
  exact eq

theorem complexScalar_form (z : ℂ) (x y : T) :
    B (complexScalar d L z x) (complexScalar d L z y) =
      Complex.normSq z * B x y := by
  simp only [complexScalar_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,L.property.2.2.2.1,structure_skew d L x y,Complex.normSq_apply]
  ring

end
end ACSP.Picard.Sim.PEL


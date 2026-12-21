import ACSP.PELStructureNatural

/-! # The action of the Deligne torus on the extended vector space -/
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

def torusEnd (z : Z) : Module.End S (M) :=
  (torusCoordinates S z).re • LinearMap.id +
    (torusCoordinates S z).im • (structureOver d L S).toLinearMap

theorem torusEnd_apply (z : Z) (x : M) :
    torusEnd d L S z x = (torusCoordinates S z).re • x +
      (torusCoordinates S z).im • structureOver d L S x := rfl

theorem torusEnd_one (x : M) : torusEnd d L S 1 x = x := by
  simp [torusEnd_apply,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

theorem torusEnd_mul (z w : Z) (x : M) :
    torusEnd d L S (z*w) x = torusEnd d L S z (torusEnd d L S w x) := by
  simp only [torusEnd_apply,map_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    neg_mul,one_mul,zero_mul,add_zero,add_smul,neg_smul,map_add,
    map_smul,structureOver_sq,smul_add,smul_neg]
  simp only [smul_smul,mul_comm]
  abel

def torusAut (z : (Z)ˣ) : (M) ≃ₗ[S] (M) :=
  LinearEquiv.ofLinearMap (torusEnd d L S z.val) (torusEnd d L S (z⁻¹).val)
    (by apply LinearMap.ext; intro x
        rw [LinearMap.comp_apply,← torusEnd_mul,Units.mul_inv,torusEnd_one]; rfl)
    (by apply LinearMap.ext; intro x
        rw [LinearMap.comp_apply,← torusEnd_mul,Units.inv_mul,torusEnd_one]; rfl)

theorem torusEnd_commute (z : Z) (c : E) (x : M) :
    torusEnd d L S z (fieldAction S c x) = fieldAction S c (torusEnd d L S z x) := by
  rw [torusEnd_apply,torusEnd_apply,structureOver_commute,map_add,map_smul,map_smul]

theorem torusEnd_pair (z : Z) (x y : M) :
    BS (torusEnd d L S z x) (torusEnd d L S z y) = torusNorm S z * BS x y := by
  simp only [torusEnd_apply,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,structureOver_pair,structureOver_skew d L S x y,torusNorm_eq]
  ring

end
end ACSP.Picard.Sim.PEL


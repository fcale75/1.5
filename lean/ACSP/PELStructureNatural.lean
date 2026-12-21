import ACSP.PELStructureExtension

/-! # Scalar extension of the complex structure is natural -/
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
variable {S} {U : Type} [CommRing U] [Algebra ℝ U] [Algebra ℚ U] [IsScalarTower ℚ ℝ U]
    (f : S →ₐ[ℝ] U)
local notation "f₀" => (f.restrictScalars ℚ)

theorem changeVector_scalar (s : S) (x : M) :
    changeVector f₀ a (s • x) = f s • changeVector f₀ a x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul x y =>
    rw [TensorProduct.smul_tmul',smul_eq_mul]
    change f (s*x) ⊗ₜ[ℚ] y = f s • (f x ⊗ₜ[ℚ] y)
    rw [map_mul,TensorProduct.smul_tmul',smul_eq_mul]

theorem changeVector_real (x : T) :
    changeVector f₀ a (changeVector base a x) =
      changeVector (IsScalarTower.toAlgHom ℚ ℝ U) a x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y =>
    change f (algebraMap ℝ S x) ⊗ₜ[ℚ] y = algebraMap ℝ U x ⊗ₜ[ℚ] y
    rw [f.commutes]

theorem structureOver_natural (x : M) :
    changeVector f₀ a (structureOver d L S x) =
      structureOver d L U (changeVector f₀ a x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul x y =>
    rw [extend_vector S base x y,map_smul,changeVector_scalar,changeVector_scalar,
      structureOver_real,changeVector_real,changeVector_real,map_smul,structureOver_real]

end
end ACSP.Picard.Sim.PEL


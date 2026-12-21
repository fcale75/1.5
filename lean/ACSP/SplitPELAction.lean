import ACSP.SplitPELScalar

/-! # Scalar action of the split CM algebra on the scalar extension -/
namespace ACSP.Picard.Sim.Geometric
open Matrix NumberField Hermitian.QuaternionModel QuadraticAlgebra Auxiliary NegativeLines
open scoped Matrix MatrixGroups TensorProduct
noncomputable section
variable {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local instance : NumberField E := NumberField.of_module_finite F E
local notation "I" => F →ₐ[ℚ] K
local notation "T" => (QuadraticAlgebra F a 0) →ₐ[ℚ] K
local notation "C" => Fintype.card (T) = Module.finrank ℚ E
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local notation "J" => (QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3
local notation "V" => ((QuadraticAlgebra F a 0 →ₐ[ℚ] K) × Fin 3) → K
variable (d : Fin 3 → Fˣ)
local notation "M" => K ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "D" => K ⊗[ℚ] (QuadraticAlgebra F a 0)

def scalarAction (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (K : Type)
    [Field K] [CharZero K] : K ⊗[ℚ] (QuadraticAlgebra F a 0) →ₐ[K]
    K ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0) :=
  Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom ℚ
    (QuadraticAlgebra F a 0) (Fin 3 → QuadraticAlgebra F a 0))

theorem vectorComponents_scalar (count : C) (u : D) (x : M) (z : J) :
    vectorComponents count (scalarAction a K u * x) z =
      component z.1 u * vectorComponents count x z := by
  induction u using TensorProduct.inductionOn with
  | add u v h h' => rw [map_add,add_mul,map_add,Pi.add_apply,h,h',map_add,add_mul]
  | tmul b u =>
    induction x using TensorProduct.inductionOn with
    | add x y h h' => rw [mul_add,map_add,Pi.add_apply,h,h',map_add,Pi.add_apply,mul_add]
    | tmul c x =>
      rw [scalarAction,Algebra.TensorProduct.map_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        vectorComponents_tmul,vectorComponents_tmul,component,AlgHom.liftEquiv_tmul]
      change (b*c) * z.1 (u * x z.2) = (b * z.1 u) * (c * z.1 (x z.2))
      rw [map_mul]
      ring

end
end ACSP.Picard.Sim.Geometric

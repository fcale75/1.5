import ACSP.IntegralSplitOrder
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! # Identification with the scalar extension of the rational polarization -/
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

def vectorComponents (count : C) : (M) ≃ₗ[K] (V) :=
  let e := AlgEquiv.ofBijective (evaluation ℚ E K) (evaluation_bijective ℚ E K count)
  let r : (Fin 3 → (T) → K) ≃ₗ[K] (V) := {
    toFun := fun v z => v z.2 z.1
    invFun := fun v i τ => v (τ,i)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  (TensorProduct.piRight ℚ K K (fun _ : Fin 3 => E)).trans
    ((LinearEquiv.piCongrRight (fun _ => e.toLinearEquiv)).trans r)

theorem vectorComponents_tmul (count : C) (b : K) (x : Fin 3 → E) :
    vectorComponents count (b ⊗ₜ[ℚ] x) = b • rationalVector K x := by
  funext z
  exact AlgHom.liftEquiv_tmul z.1 b (x z.2)

theorem localPair_scaled (x y : V) (b c : K) :
    localPair d (b • x) (c • y) = localPair d x y * (b*c) := by
  unfold localPair
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem localPair_baseChange (count : C) (x y : M) :
    localPair d (vectorComponents count x) (vectorComponents count y) =
      (PEL.pairing δ (diagonalForm a d)).baseChange K x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' h h' =>
    rw [map_add,map_add,LinearMap.add_apply,← h,← h']
    simp only [localPair,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  | tmul b x =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' =>
      rw [map_add,map_add,← h,← h']
      simp only [localPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    | tmul c y =>
      rw [vectorComponents_tmul,vectorComponents_tmul,localPair_scaled,localPair_rational d count,
        LinearMap.BilinForm.baseChange_tmul,Algebra.smul_def]

end
end ACSP.Picard.Sim.Geometric

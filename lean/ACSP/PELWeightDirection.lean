import ACSP.PELWeightIdentities

/-! # The positive root maps the negative eigenspace to the positive one -/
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
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "X₀" => Module.End ℂ (ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "J₀" => structureOver d L ℂ
local notation "P₀" => pelTangent (a := a) d ℂ
open scoped Classical
local notation "Emb" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ
local notation "Idx" => ((QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ) × Fin 3
local notation "pol" => LinearMap.BilinForm.baseChange ℂ (pairing δ (diagonalForm a d))
local notation "coords" => vectorComponents (AlgHom.card ℚ (QuadraticAlgebra F a 0) ℂ)

theorem positive_direction {X : X₀} (h : HasWeight d L X torusRatio) (x : W) :
    J₀ (X x) = ι • X x ∧ X (J₀ x) = (-ι) • X x := by
  have ne : (1:ℂ)+ι ≠ 0 := by intro e; simpa using congrArg Complex.re e
  let w := Units.mk0 (1+ι) ne
  let z := torusUnits (Algebra.ofId ℝ ℂ) (torusPoint w)
  have coord : torusCoordinates ℂ z.val = ⟨1,1⟩ := by
    rw [show z.val = _ from torusUnits_apply _ _,torusMap_coordinates,torusPoint_coordinates]
    simp [w]
  have ratio : torusRatio z = ι := by
    change ((torusCoordinates ℂ z.val).re + (torusCoordinates ℂ z.val).im * ι) /
      ((torusCoordinates ℂ z.val).re - (torusCoordinates ℂ z.val).im * ι) = _
    rw [coord]
    change (1 + 1*ι)/(1-1*ι) = ι
    rw [one_mul,div_eq_iff (show (1:ℂ)-ι ≠ 0 by intro e; simpa using congrArg Complex.re e),
      mul_sub,mul_one,Complex.I_mul_I,sub_neg_eq_add,add_comm]
  have e := h z x
  rw [deligne_action,deligne_action,torusEnd_apply,torusEnd_apply,ratio,coord] at e
  have anti : X (J₀ x) = -J₀ (X x) := by rw [positive_anti d L h,neg_neg]
  simp only [one_smul,map_add,smul_add,anti,smul_neg] at e
  have eq : J₀ (X x) = ι • X x := by
    apply smul_right_injective (W) ne
    dsimp only
    rw [smul_smul,add_mul,one_mul,Complex.I_mul_I,add_smul,one_smul,
      add_smul,neg_one_smul]
    calc
      _ = (X x + J₀ (X x)) + ι • J₀ (X x) - X x := by abel
      _ = _ := by rw [e]; abel
  exact ⟨eq,by rw [anti,eq,neg_smul]⟩

end
end ACSP.Picard.Sim.PEL


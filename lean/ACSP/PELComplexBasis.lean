import ACSP.PELDualCartan
import ACSP.SplitPELScalar

/-! # A basis indexed by the complex embeddings of the CM field -/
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

def cmVector (z : Idx) : W := (coords).symm (Pi.single z 1)

theorem cmVector_components (z : Idx) :
    coords (cmVector z) = Pi.single z 1 := (coords).apply_symm_apply _

theorem cmVector_self (z : Idx) : coords (cmVector z) z = 1 := by
  rw [cmVector_components,Pi.single_eq_same]

theorem cmVector_other {z u : Idx} (h : u ≠ z) : coords (cmVector z) u = 0 := by
  rw [cmVector_components,Pi.single_eq_of_ne h]

theorem cmVector_expand (x : W) :
    (∑ z : Idx, coords x z • cmVector z) = x := by
  apply (coords).injective
  funext w
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single w]
  · rw [map_smul,Pi.smul_apply,cmVector_self,smul_eq_mul,mul_one]
  · intro z _ ne
    rw [map_smul,Pi.smul_apply,cmVector_other (Ne.symm ne),smul_zero]
  simp

theorem field_coordinates (c : E) (x : W) (z : Idx) :
    coords (fieldAction ℂ c x) z = z.1 c * coords x z := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,mul_add]
  | tmul b x =>
    rw [fieldAction,LinearMap.baseChange_tmul,vectorComponents_tmul,vectorComponents_tmul]
    change b * z.1 (c * x z.2) = z.1 c * (b * z.1 (x z.2))
    rw [map_mul,mul_left_comm]

theorem cmVector_scalar (c : E) (z : Idx) :
    fieldAction ℂ c (cmVector z) = z.1 c • cmVector z := by
  apply (coords).injective
  funext u
  rw [field_coordinates,map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases e : u = z
  · rw [e]
  rw [cmVector_other e,mul_zero,mul_zero]

theorem cmVector_block {X : X₀} (h : X ∈ P₀) {u v : Idx} (ne : u.1 ≠ v.1) :
    coords (X (cmVector u)) v = 0 := by
  by_contra nz
  apply ne
  apply AlgHom.ext
  intro c
  have eq := h.1 c (cmVector u)
  rw [cmVector_scalar,map_smul] at eq
  have e := congrFun (congrArg (coords) eq) v
  rw [map_smul,Pi.smul_apply,smul_eq_mul,field_coordinates] at e
  exact mul_right_cancel₀ nz e

end
end ACSP.Picard.Sim.PEL


import ACSP.PELPhaseEntry

/-! # An elementary infinitesimal isometry and its conjugate entry -/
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

theorem cmVector_right' (z : Idx) (x : W) :
    pol x (cmVector z) = -traceWeight d z * coords x (otherIndex z) := by
  have h := cmVector_right d (otherIndex z) x
  rwa [otherIndex_twice,traceWeight_bar] at h

def rootOperator (u v : Idx) : X₀ where
  toFun x := coords x u • cmVector v -
    ((traceWeight d v / traceWeight d u) * coords x (otherIndex v)) • cmVector (otherIndex u)
  map_add' x y := by
    simp only [map_add,Pi.add_apply,mul_add,add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,smul_sub,smul_smul,RingHom.id_apply]
    rw [mul_left_comm (traceWeight d v / traceWeight d u)]

theorem rootOperator_apply (u v : Idx) (x : W) :
    rootOperator d u v x = coords x u • cmVector v -
      ((traceWeight d v / traceWeight d u) * coords x (otherIndex v)) • cmVector (otherIndex u) :=
  rfl

theorem rootOperator_tangent {u v : Idx} (same : u.1 = v.1) :
    rootOperator d u v ∈ P₀ := by
  refine ⟨?_,0,?_⟩
  · intro c x
    rw [rootOperator_apply,rootOperator_apply,field_coordinates,field_coordinates,map_sub,
      map_smul,map_smul,cmVector_scalar,cmVector_scalar]
    have eq : (otherIndex u).1 = (otherIndex v).1 := congrArg bar same
    rw [eq,smul_smul,smul_smul,same,mul_comm (v.1 c)]
    congr 1
    ring_nf
  intro x y
  simp only [rootOperator_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,cmVector_left,cmVector_right',traceWeight_bar,otherIndex_twice]
  field_simp [traceWeight_ne d u]
  ring

theorem rootOperator_column {u v : Idx} (same : u.1 = v.1) :
    rootOperator d u v (cmVector u) = cmVector v := by
  have ne : otherIndex v ≠ u :=
    fun e => bar_ne v.1 ((congrArg Prod.fst e).trans same)
  rw [rootOperator_apply,cmVector_self,cmVector_other ne,one_smul,mul_zero,zero_smul,sub_zero]

end
end ACSP.Picard.Sim.PEL


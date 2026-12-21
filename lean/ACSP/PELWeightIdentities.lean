import ACSP.PELComplexEntries

/-! # A nontrivial adjoint weight has zero multiplier derivative -/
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

def positiveTangent : Submodule ℂ (X₀) where
  carrier := {X | X ∈ P₀ ∧ HasWeight d L X torusRatio}
  zero_mem' := ⟨Submodule.zero_mem _,by intro z x; simp⟩
  add_mem' := by
    rintro X Y ⟨hx,h⟩ ⟨hy,k⟩
    refine ⟨Submodule.add_mem _ hx hy,?_⟩
    intro z x
    simp only [LinearMap.add_apply,map_add,h z x,k z x,smul_add]
  smul_mem' := by
    rintro t X ⟨hx,h⟩
    refine ⟨Submodule.smul_mem _ _ hx,?_⟩
    intro z x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,h,smul_comm]

theorem positive_anti {X : X₀} (h : HasWeight d L X torusRatio) (x : W) :
    J₀ (X x) = - X (J₀ x) := by
  let z := torusUnits (Algebra.ofId ℝ ℂ) (torusPoint imaginaryUnit)
  have coord : torusCoordinates ℂ z.val = ⟨0,1⟩ := by
    rw [show z.val = _ from torusUnits_apply _ _,torusMap_coordinates,torusPoint_coordinates]
    simp [imaginaryUnit]
  have ratio : torusRatio z = -1 := by
    change ((torusCoordinates ℂ z.val).re + (torusCoordinates ℂ z.val).im * ι) /
      ((torusCoordinates ℂ z.val).re - (torusCoordinates ℂ z.val).im * ι) = _
    rw [coord]
    simp [Complex.I_ne_zero]
  have e := h z x
  rw [deligne_action,deligne_action,torusEnd_apply,torusEnd_apply,ratio,coord] at e
  simpa using e

theorem positive_skew {X : X₀} (h : X ∈ positiveTangent d L) (x y : W) :
    pol (X x) y + pol x (X y) = 0 := by
  obtain ⟨c,hc⟩ := h.1.2
  have e := hc (J₀ x) (J₀ y)
  have anti (u : W) : X (J₀ u) = - J₀ (X u) := by rw [positive_anti d L h.2,neg_neg]
  rw [anti,anti,map_neg,LinearMap.neg_apply,map_neg,structureOver_pair,structureOver_pair,
    structureOver_pair,← hc] at e
  linear_combination -e / 2

theorem conjugate_zero {X : X₀} (h : X ∈ positiveTangent d L) {u v : Idx}
    (zero : coords (X (cmVector u)) v = 0) :
    coords (X (cmVector (otherIndex v))) (otherIndex u) = 0 := by
  have e := positive_skew d L h (cmVector u) (cmVector (otherIndex v))
  rw [cmVector_right,cmVector_left,zero,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left (traceWeight_ne d u)

end
end ACSP.Picard.Sim.PEL


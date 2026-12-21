import ACSP.PELComplexScalars

/-! # The homomorphism from the nonzero complex numbers to real similitudes -/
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

theorem scalar_in_image (z : ℂˣ) :
    ((Units.map Complex.normSq.toMonoidHom z),scalarAut d L z) ∈
      Set.range (pelAction ℝ a d) := by
  rw [pelAction_range]
  exact ⟨complexScalar_commute d L z.val,complexScalar_form d L z.val⟩

def hodgeHom : ℂˣ →* groupOver ℝ a d where
  toFun z := (scalar_in_image d L z).choose
  map_one' := by
    apply pelAction_injective ℝ d
    rw [(scalar_in_image d L 1).choose_spec,map_one,map_one]
    exact Prod.ext rfl (LinearEquiv.ext (complexScalar_one d L))
  map_mul' z w := by
    apply pelAction_injective ℝ d
    rw [(scalar_in_image d L (z*w)).choose_spec,map_mul (pelAction ℝ a d),(scalar_in_image d L z).choose_spec,
      (scalar_in_image d L w).choose_spec,map_mul]
    exact Prod.ext rfl (LinearEquiv.ext (complexScalar_mul d L z.val w.val))

theorem hodge_multiplier (z : ℂˣ) :
    (pelAction ℝ a d (hodgeHom d L z)).1.val = Complex.normSq z.val :=
  congrArg (fun p => p.1.val) (scalar_in_image d L z).choose_spec

theorem hodge_action (z : ℂˣ) (x : T) :
    (pelAction ℝ a d (hodgeHom d L z)).2 x = z.val.re • x + z.val.im • L.val x :=
  congrArg (fun p => p.2 x) (scalar_in_image d L z).choose_spec

def imaginaryUnit : ℂˣ := Units.mk0 ι Complex.I_ne_zero

theorem hodge_at_i (x : T) :
    (pelAction ℝ a d (hodgeHom d L imaginaryUnit)).2 x = L.val x := by
  rw [hodge_action]
  exact complexScalar_i d L x

theorem hodge_injective : Function.Injective (hodgeHom (a := a) d) := by
  intro P Q h
  apply Subtype.ext
  funext x
  rw [← hodge_at_i d P,← hodge_at_i d Q,h]

end
end ACSP.Picard.Sim.PEL


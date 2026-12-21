import ACSP.PELDualField

/-! # Reduction modulo epsilon and the action on vectors -/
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

variable {S : Type} [CommRing S] [Algebra ℚ S]
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)

open scoped DualNumber
open TrivSqZeroExt
local notation "W" => (DualNumber S) ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "q" => pairing δ (diagonalForm a d)
local notation "q₀" => LinearMap.BilinForm.baseChange S (pairing δ (diagonalForm a d))
local notation "G₁" => groupOver (DualNumber S) a d
local notation "action" => pelAction (DualNumber S) a d
local notation "red" => pushGroup d (fstHom ℚ S S) a
local notation "lie" => pelTangent (a := a) d S

theorem pel_preserves (g : groupOver S a d) (x y : M) :
    q₀ ((pelAction S a d g).2 x) ((pelAction S a d g).2 y) =
      (pelAction S a d g).1.val * q₀ x y :=
  ((pelAction_range S d _ _).mp ⟨g,rfl⟩).2 x y

theorem pel_faithful {g h : groupOver S a d}
    (eq : ∀ x, (pelAction S a d g).2 x = (pelAction S a d h).2 x) : g = h := by
  apply pelAction_injective S d
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext eq)
  obtain ⟨x,y,p⟩ := pairing_one (a := a) (S := S) d
  have e := pel_preserves d g x y
  rw [eq,eq,pel_preserves,p,mul_one,mul_one] at e
  exact e.symm

theorem pel_reduction (g : G₁) (x : W) :
    vectorValue (((action) g).2 x) = (pelAction S a d ((red) g)).2 (vectorValue x) :=
  pelAction_natural d (fstHom ℚ S S) g x

theorem reduction_iff (g : G₁) :
    (red) g = 1 ↔ ∀ x, vectorValue (((action) g).2 x) = vectorValue x := by
  constructor
  · intro h x
    rw [pel_reduction,h,map_one]
    rfl
  intro h
  apply pel_faithful
  intro x
  rw [map_one]
  have e := h (dualVector x 0)
  rw [pel_reduction,dualVector_value] at e
  exact e

theorem multiplier_reduction (g : G₁) (h : (red) g = 1) :
    ((action) g).1 = firstOrderUnit ((action) g).1.val.snd := by
  apply Units.ext
  apply TrivSqZeroExt.ext
  · have e : (pelAction S a d ((red) g)).1.val = 1 := by rw [h,map_one]; rfl
    simpa only [firstOrderUnit,fst_add,fst_one,fst_inr,add_zero] using
      (show ((action) g).1.val.fst = 1 from e)
  simp [firstOrderUnit]

theorem action_reduction (g : G₁) (h : (red) g = 1) :
    ((action) g).2 = firstOrderAut (firstOrderPart ((action) g).2) := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨x,y,rfl⟩ := dualVector_surj v
  rw [firstOrderPart_apply _ ((reduction_iff d g).mp h),firstOrderAut_apply]

theorem derivative_mem (g : G₁) (h : (red) g = 1) :
    firstOrderPart ((action) g).2 ∈ lie := by
  rw [dual_in_image]
  exact ⟨_,g,Prod.ext (multiplier_reduction d g h) (action_reduction d g h)⟩

end
end ACSP.Picard.Sim.PEL


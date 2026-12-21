import ACSP.PELDifferential

/-! # Conjugation on the kernel agrees with conjugation on the tangent space -/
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
local notation "ker₁" => MonoidHom.ker (pushGroup d (fstHom ℚ S S) a)
local notation "inc" => pushGroup d (inlAlgHom ℚ S S) a
local notation "image" => pelAction S a d

theorem lift_action (g : groupOver S a d) (x y : M) :
    ((action) ((inc) g)).2 (dualVector x y) =
      dualVector (((image) g).2 x) (((image) g).2 y) := by
  have nat (u : M) : ((action) ((inc) g)).2 (constantVector u) =
      constantVector (((image) g).2 u) :=
    (pelAction_natural d (inlAlgHom ℚ S S) g u).symm
  rw [dualVector,map_add,map_smul,nat,nat,dualVector]

theorem lift_reduces (g : groupOver S a d) : (red) ((inc) g) = g := by
  apply pel_faithful
  intro x
  have h := pel_reduction d ((inc) g) (dualVector x 0)
  rw [lift_action,dualVector_value,dualVector_value] at h
  exact h.symm

def tangentConjugate (g : groupOver S a d) (k : ker₁) : ker₁ :=
  ⟨(inc) g * k.val * ((inc) g)⁻¹,by
    change (red) _ = 1
    rw [map_mul,map_mul,map_inv,show (red) k.val = 1 from k.property,mul_one,mul_inv_cancel]⟩

theorem differential_conjugate (g : groupOver S a d) (k : ker₁) (x : M) :
    (differential d (tangentConjugate d g k)).val (((image) g).2 x) =
      ((image) g).2 ((differential d k).val x) := by
  have e : (tangentConjugate d g k).val * (inc) g = (inc) g * k.val :=
    inv_mul_cancel_right _ _
  have eq := congrArg (fun h => ((action) h).2 (dualVector x 0)) e
  change ((action) ((tangentConjugate d g k).val * (inc) g)).2 (dualVector x 0) =
    ((action) ((inc) g * k.val)).2 (dualVector x 0) at eq
  rw [map_mul,map_mul,Prod.snd_mul,Prod.snd_mul,LinearEquiv.mul_apply,LinearEquiv.mul_apply,
    lift_action,differential_apply,differential_apply,lift_action,map_zero,
    zero_add,zero_add,dualVector_eq] at eq
  exact eq.2

end
end ACSP.Picard.Sim.PEL


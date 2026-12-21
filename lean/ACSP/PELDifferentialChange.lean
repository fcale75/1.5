import ACSP.PELDualChange

/-! # Scalar multiplication and functoriality of the tangent space -/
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
variable {U : Type} [CommRing U] [Algebra ℚ U] (f : S →ₐ[ℚ] U) (t : U)

theorem push_firstOrder (k : ker₁) (x : M) :
    (pelAction (DualNumber U) a d (pushGroup d (dualChange f t) a k.val)).2
      (dualVector (changeVector f a x) 0) =
    dualVector (changeVector f a x) (t • changeVector f a ((differential d k).val x)) := by
  have e := pelAction_natural d (dualChange f t) k.val (dualVector x 0)
  rw [differential_apply,change_dualVector,change_dualVector,map_zero,smul_zero,zero_add] at e
  exact e.symm

theorem push_reduces (k : ker₁) :
    pushGroup d (fstHom ℚ U U) a (pushGroup d (dualChange f t) a k.val) = 1 := by
  apply pel_faithful
  intro x
  rw [map_one]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul u y =>
    rw [extend_vector U f u y,map_smul,map_smul]
    have e := congrArg vectorValue (push_firstOrder d f t k ((1:S) ⊗ₜ[ℚ] y))
    rw [pel_reduction,dualVector_value,dualVector_value] at e
    exact congrArg (u • ·) e

def tangentChange (k : ker₁) : (pushGroup d (fstHom ℚ U U) a).ker :=
  ⟨_,push_reduces d f t k⟩

theorem differential_change (k : ker₁) (x : M) :
    (differential d (tangentChange d f t k)).val (changeVector f a x) =
      t • changeVector f a ((differential d k).val x) := by
  have e := differential_apply d (tangentChange d f t k) (changeVector f a x) 0
  rw [zero_add] at e
  exact (dualVector_eq.mp (e.symm.trans (push_firstOrder d f t k x))).2

theorem differential_scale (s : S) (k : ker₁) :
    differential d (tangentChange d (AlgHom.id ℚ S) s k) = s • differential d k := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have h (u : M) : changeVector (AlgHom.id ℚ S) a u = u := by
    induction u using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,hu,hv]
    | tmul r z => rfl
  have e := differential_change d (AlgHom.id ℚ S) s k x
  rw [h,h] at e
  exact e

end
end ACSP.Picard.Sim.PEL


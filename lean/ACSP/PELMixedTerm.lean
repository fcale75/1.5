import ACSP.PELDifferentialChange

/-! # The mixed coefficient in conjugation over two dual variables -/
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
local notation "ext₁" => tangentChange d (inlAlgHom ℚ S S) 1

theorem differential_extend (k : ker₁) (x y : M) :
    (differential d ((ext₁) k)).val (dualVector x y) =
      dualVector ((differential d k).val x) ((differential d k).val y) := by
  have e (u : M) : (differential d ((ext₁) k)).val (constantVector u) =
      constantVector ((differential d k).val u) := by
    have h := differential_change d (inlAlgHom ℚ S S) 1 k u
    exact h.trans (one_smul (DualNumber S) (constantVector ((differential d k).val u)))
  rw [dualVector,map_add,map_smul,e,e,dualVector]

theorem infinitesimal_conjugate (k l : ker₁) (x : M) :
    (differential d (tangentConjugate d k.val ((ext₁) l))).val (constantVector x) =
      dualVector ((differential d l).val x)
        (((differential d k).val * (differential d l).val -
            (differential d l).val * (differential d k).val) x) := by
  let X := (differential d k).val
  have h := differential_conjugate d k.val ((ext₁) l) (dualVector x (-X x))
  rw [differential_apply,show -X x + (differential d k).val x = 0 from neg_add_cancel _,
    dualVector_zero,differential_extend,differential_apply,map_neg,add_comm,
    ← sub_eq_add_neg] at h
  exact h

theorem differential_bracket (k l : ker₁) (x : M) :
    vectorDerivative
      ((differential d (tangentConjugate d k.val ((ext₁) l))).val (constantVector x)) =
      ((differential d k).val * (differential d l).val -
        (differential d l).val * (differential d k).val) x := by
  rw [infinitesimal_conjugate,dualVector_derivative]

end
end ACSP.Picard.Sim.PEL


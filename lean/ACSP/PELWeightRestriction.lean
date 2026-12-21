import ACSP.PELRationalWeight

/-! # Restriction to the scalar subtorus is defined over the rationals -/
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

variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "M" => S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)

theorem rationalWeight_natural {U : Type} [CommRing U] [Algebra ℚ U] (f : S →ₐ[ℚ] U)
    (t : Sˣ) : pushGroup d f a (rationalWeight S a d t) =
      rationalWeight U a d (Units.map f.toRingHom.toMonoidHom t) := by
  apply pelAction_injective U d
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext ?_)
  · change f (pelAction S a d (rationalWeight S a d t)).1.val = _
    rw [weight_multiplier,weight_multiplier,Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val,map_pow]
    rfl
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul x y =>
    rw [extend_vector U f x y,map_smul,map_smul,← pelAction_natural,weight_action,weight_action]
    congr 1
    rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    change f t.val ⊗ₜ[ℚ] y = f t.val • (f 1 ⊗ₜ[ℚ] y)
    rw [map_one,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

variable [Algebra ℝ S] [IsScalarTower ℚ ℝ S] (L : RealStructures a d)
local notation "Z" => S ⊗[ℝ] ℂ

def realSubtorus : Sˣ →* (Z)ˣ :=
  Units.map (algebraMap S (Z)).toMonoidHom

omit [Algebra ℚ S] [IsScalarTower ℚ ℝ S] in
theorem realSubtorus_coordinates (t : Sˣ) :
    torusCoordinates S (realSubtorus S t).val = ⟨t.val,0⟩ := by
  change torusCoordinates S (t.val ⊗ₜ[ℝ] (1:ℂ)) = _
  rw [torusCoordinates_tmul,Complex.one_re,Complex.one_im,map_one,map_zero,mul_one,mul_zero]

theorem deligne_weight (t : Sˣ) : deligneHom d L S (realSubtorus S t) =
    rationalWeight S a d t := by
  apply pelAction_injective S d
  refine Prod.ext (Units.ext ?_) (LinearEquiv.ext ?_)
  · rw [deligne_multiplier,weight_multiplier,torusNorm_eq,realSubtorus_coordinates,
      Units.val_pow_eq_pow_val]
    simp
  intro x
  rw [deligne_action,torusEnd_apply,weight_action,realSubtorus_coordinates]
  simp

end
end ACSP.Picard.Sim.PEL


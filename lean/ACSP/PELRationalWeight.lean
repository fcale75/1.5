import ACSP.PELHodgeNoncentral

/-! # The rational central cocharacter of scalar similitudes -/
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

def weightAut (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (t : Sˣ) :
    (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) ≃ₗ[S]
      (S ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) where
  toFun x := t.val • x
  invFun x := (t⁻¹).val • x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  left_inv x := by simp only [smul_smul,Units.inv_mul,one_smul]
  right_inv x := by simp only [smul_smul,Units.mul_inv,one_smul]

theorem weight_mem (t : Sˣ) :
    (t^2,weightAut S a t) ∈ Set.range (pelAction S a d) := by
  rw [pelAction_range]
  refine ⟨fun z x => (map_smul (fieldAction S z) t.val x).symm,?_⟩
  intro x y
  change ((pairing δ (diagonalForm a d)).baseChange S) (t.val • x) (t.val • y) = _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,
    Units.val_mul,sq,mul_assoc]

def rationalWeight (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) :
    Sˣ →* groupOver S a d where
  toFun t := (weight_mem (a := a) d S t).choose
  map_one' := by
    apply pelAction_injective S d
    rw [(weight_mem (a := a) d S 1).choose_spec,map_one,one_pow]
    exact Prod.ext rfl (LinearEquiv.ext fun x => one_smul S x)
  map_mul' s t := by
    apply pelAction_injective S d
    rw [(weight_mem (a := a) d S (s*t)).choose_spec,map_mul (pelAction S a d),
      (weight_mem (a := a) d S s).choose_spec,(weight_mem (a := a) d S t).choose_spec,mul_pow]
    exact Prod.ext rfl (LinearEquiv.ext fun x => mul_smul s.val t.val x)

theorem weight_action (t : Sˣ) (x : M) :
    (pelAction S a d (rationalWeight S a d t)).2 x = t.val • x :=
  congrArg (fun p => p.2 x) (weight_mem (a := a) d S t).choose_spec

theorem weight_multiplier (t : Sˣ) :
    (pelAction S a d (rationalWeight S a d t)).1 = t^2 :=
  congrArg Prod.fst (weight_mem (a := a) d S t).choose_spec

theorem weight_central (t : Sˣ) (g : groupOver S a d) :
    Commute (rationalWeight S a d t) g := by
  apply pelAction_injective S d
  rw [map_mul,map_mul]
  refine Prod.ext (mul_comm _ _) (LinearEquiv.ext ?_)
  intro x
  change (pelAction S a d (rationalWeight S a d t)).2 ((pelAction S a d g).2 x) =
    (pelAction S a d g).2 ((pelAction S a d (rationalWeight S a d t)).2 x)
  rw [weight_action,weight_action,map_smul]

end
end ACSP.Picard.Sim.PEL


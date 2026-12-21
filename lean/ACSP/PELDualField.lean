import ACSP.PELDualPairing

/-! # The field action and the uniqueness of the multiplier -/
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

theorem dualVector_field (c : E) (x y : M) :
    fieldAction (DualNumber S) c (dualVector x y) =
      dualVector (fieldAction S c x) (fieldAction S c y) := by
  have h (v : M) : fieldAction (DualNumber S) c (constantVector v) =
      constantVector (fieldAction S c v) := by
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | tmul s x => rfl
  rw [dualVector,map_add,map_smul,h,h,dualVector]

theorem dual_field_iff (X : Module.End S (M)) :
    (∀ c x, firstOrderAut X (fieldAction (DualNumber S) c x) =
      fieldAction (DualNumber S) c (firstOrderAut X x)) ↔
    ∀ c x, X (fieldAction S c x) = fieldAction S c (X x) := by
  constructor
  · intro h c x
    have e := h c (dualVector x 0)
    rw [dualVector_field,firstOrderAut_apply,firstOrderAut_apply,dualVector_field,
      map_zero,zero_add,zero_add,dualVector_eq] at e
    exact e.2
  intro h c v
  obtain ⟨x,y,rfl⟩ := dualVector_surj v
  rw [dualVector_field,firstOrderAut_apply,firstOrderAut_apply,dualVector_field,map_add,h]

theorem pairing_one : ∃ x y : M, q₀ x y = 1 := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Fin 3 → E)
  have ex : ∃ y, q x y ≠ 0 := by
    by_contra! none
    have unit : IsUnit (diagonalForm a d) :=
      (GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)).isUnit
    exact hx (vecMul_injective_of_isUnit unit
      ((separate δ (diagonalForm a d) root_nonzero none).trans (zero_vecMul _).symm))
  obtain ⟨y,hy⟩ := ex
  refine ⟨(1:S) ⊗ₜ[ℚ] ((q x y)⁻¹ • x), (1:S) ⊗ₜ[ℚ] y,?_⟩
  rw [LinearMap.BilinForm.baseChange_tmul,map_smul,LinearMap.smul_apply,smul_eq_mul,
    inv_mul_cancel₀ hy,one_smul,one_mul]

theorem dual_in_image (X : Module.End S (M)) :
    X ∈ lie ↔ ∃ c : S, (firstOrderUnit c,firstOrderAut X) ∈ Set.range (action) := by
  simp only [pelAction_range,dual_field_iff,firstOrder_similitude]
  exact (exists_and_left).symm

end
end ACSP.Picard.Sim.PEL


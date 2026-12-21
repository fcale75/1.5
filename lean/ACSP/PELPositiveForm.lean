import ACSP.PELTracePositive

/-! # The positive form attached to a point of the polarized domain -/
namespace ACSP.Picard.Sim.PEL
open Matrix NegativeLines
open scoped ComplexConjugate Matrix
noncomputable section
local notation "ι" => Complex.I
open NumberField Hermitian.QuaternionModel Inversion.Index Module
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
open Geometric
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))

variable (L : RealStructures a d) (σ : F →+* ℝ)
local notation "EndT" => Module.End ℝ (ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))

include ha σ in
theorem real_skew (x y : T) : B y x = -B x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    rw [map_add,map_add,LinearMap.add_apply,hx,hz,neg_add]
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz =>
      rw [map_add,LinearMap.add_apply,map_add,hy,hz,neg_add]
    | tmul s y =>
      rw [LinearMap.BilinForm.baseChange_tmul,LinearMap.BilinForm.baseChange_tmul,
        skew δ _ root_star (diagonal_hermitian ha d σ),neg_smul,mul_comm]

def positiveForm : LinearMap.BilinForm ℝ (T) :=
  LinearMap.BilinForm.comp (B) LinearMap.id (L.property.1.mk' L.val)

omit [IsTotallyReal F] in
theorem positiveForm_apply (x y : T) : positiveForm d L x y = B x (L.val y) := rfl

omit [IsTotallyReal F] in
theorem positiveForm_pos (x : T) (ne : x ≠ 0) : 0 < positiveForm d L x x :=
  L.property.2.2.2.2 x ne

include ha σ in
theorem positiveForm_symm : (positiveForm d L).IsSymm := by
  constructor
  intro x y
  rw [positiveForm_apply,positiveForm_apply,real_skew ha d σ (L.val y) x,
    structure_skew,neg_neg]

def cartan (X : EndT) : EndT :=
  - (L.property.1.mk' L.val * X * L.property.1.mk' L.val)

omit [IsTotallyReal F] in
theorem cartan_apply (X : EndT) (x : T) :
    cartan d L X x = - L.val (X (L.val x)) := rfl

omit [IsTotallyReal F] in
theorem cartan_involutive (X : EndT) : cartan d L (cartan d L X) = X := by
  apply LinearMap.ext
  intro x
  let j := L.property.1.mk' L.val
  have neg (v : T) : L.val (-v) = - L.val v := j.map_neg v
  rw [cartan_apply,cartan_apply,L.property.2.2.1,map_neg,neg,neg_neg,
    L.property.2.2.1,neg_neg]

omit [IsTotallyReal F] in
theorem cartan_adjoint (X : EndT) (sk : ∀ x y, B (X x) y + B x (X y) = 0)
    (x y : T) : positiveForm d L (-cartan d L X x) y = positiveForm d L x (X y) := by
  rw [positiveForm_apply,positiveForm_apply,cartan_apply,neg_neg,L.property.2.2.2.1,
    eq_neg_of_add_eq_zero_left (sk _ _),structure_skew,neg_neg]

end
end ACSP.Picard.Sim.PEL


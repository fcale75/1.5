import ACSP.PELRealBracket

/-! # The Cartan involution and the Killing form of the real Lie algebra -/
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
local notation "lie" => pelTangent (a := a) d ℝ
local notation "Q" => positiveForm d L

omit [IsTotallyReal F] in
theorem positiveForm_nondegenerate : (Q).Nondegenerate := by
  constructor
  · intro x h
    by_contra ne
    exact (positiveForm_pos d L x ne).ne' (h x)
  intro y h
  by_contra ne
  exact (positiveForm_pos d L y ne).ne' (h y)

omit [IsTotallyReal F] in
theorem tangent_adjoint (X : lie) :
    ∃ c : ℝ, leftAdj (Q) (positiveForm_nondegenerate d L) X.val =
      c • (1 : EndT) - cartan d L X.val := by
  obtain ⟨_,c,h⟩ := X.property
  refine ⟨c,?_⟩
  symm
  apply (LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate (Q)
    (positiveForm_nondegenerate d L) _ _).mp
  intro x y
  rw [positiveForm_apply,positiveForm_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Module.End.one_apply,cartan_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,map_neg,LinearMap.neg_apply,L.property.2.2.2.1]
  have e := h (L.val x) y
  rw [structure_skew d L x (X.val y),structure_skew d L x y] at e
  linear_combination e

omit [IsTotallyReal F] in
theorem bracket_adjoint (X Y : lie) :
    let A := leftAdj (Q) (positiveForm_nondegenerate d L) X.val;
    -((pelAd d (cartanLie d L X)) Y).val = A * Y.val - Y.val * A := by
  obtain ⟨c,e⟩ := tangent_adjoint d L X
  dsimp only
  rw [e,pelAd_apply]
  apply LinearMap.ext
  intro x
  change -(cartan d L X.val (Y.val x) - Y.val (cartan d L X.val x)) =
    c • Y.val x - cartan d L X.val (Y.val x) - Y.val (c • x - cartan d L X.val x)
  rw [map_sub,map_smul]
  abel

omit [IsTotallyReal F] in
theorem bracket_trace_negative {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (q : LinearMap.BilinForm ℝ V) (nd : q.Nondegenerate) (space : Submodule ℝ (Module.End ℝ V))
    (symm : q.IsSymm) (pos : ∀ x, x ≠ 0 → 0 < q x x)
    (X : Module.End ℝ V) (U W : Module.End ℝ space) (nz : U ≠ 0)
    (hu : ∀ y : space, (U y).val = X * y.val - y.val * X)
    (hw : ∀ y : space, -(W y).val = leftAdj q nd X * y.val - y.val * leftAdj q nd X) :
    0 < -LinearMap.trace ℝ space (W * U) := by
  have e : -(W * U) = (-W) * U := by apply LinearMap.ext; intro; rfl
  rw [← map_neg,e]
  exact bracket_trace_pos q nd space symm pos X U (-W) nz hu hw

include ha σ in
theorem cartan_killing_positive (X : lie) (nz : pelAd d X ≠ 0) :
    0 < -LinearMap.trace ℝ (lie) (pelAd d (cartanLie d L X) * pelAd d X) := by
  exact bracket_trace_negative (Q) (positiveForm_nondegenerate d L) (lie)
    (positiveForm_symm ha d L σ) (positiveForm_pos d L) X.val _ _ nz
    (pelAd_apply d X) (bracket_adjoint d L X)

end
end ACSP.Picard.Sim.PEL


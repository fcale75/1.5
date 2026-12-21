import ACSP.PELRealBall

/-! # The rational action on complex structures is conjugation -/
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
local instance : TopologicalSpace (T) := moduleTopology ℝ (T)
local instance : IsModuleTopology ℝ (T) := ⟨rfl⟩
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j))
    (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "W" => J → V
local notation "C" => (fun j i => real b j (Units.val (d i)))
local notation "U" => (fun j => φ j δ)
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
local notation "e" => realCoordinates b φ ext pos
open QuasiSplit
variable [DecidableEq J] (s : J)
    (definite : ∀ j, j ≠ s → ∀ i, 0 < real b j (Units.val (d i)))
    {R : GL (Fin 3) ℂ}
    (basis : pullForm R (witt (1:ℂ)) = (φ s).mapMatrix (diagonalForm a d))
local notation "G" => GU (diagonalForm a d)
local notation "r" => toVariable d b φ ha ext pos s definite basis

omit [DecidableEq J] in
theorem move_at_variable (g : G) (x : T) :
    R.val *ᵥ e (realOperator d g x) s =
      (atInfinity (φ s) (conjugate_quadratic ha (φ s)) basis g).val.2.val *ᵥ (R.val *ᵥ e x s) := by
  rw [realOperator_at,undo (φ s) (conjugate_quadratic ha (φ s)) basis,
    mulVec_mulVec,← Matrix.mul_assoc,← Matrix.mul_assoc,R.val_inv,
    Matrix.one_mul,mulVec_mulVec]

include ha in
theorem move_at_definite (g : G) (L M : RealStructures a d) (x : T) {j : J} (ne : j ≠ s)
    (definite : ∀ j, j ≠ s → ∀ i, 0 < real b j (Units.val (d i))) :
    e (M.val (realOperator d g x)) j = e (realOperator d g (L.val x)) j := by
  rw [definite_formula ha d b φ ext pos s definite M _ ne,realOperator_at,realOperator_at,
    definite_formula ha d b φ ext pos s definite L _ ne,mulVec_smul]

include ext pos definite in
theorem realizes_with_places :
    Realizes d (polarizedDomain (φ s) (conjugate_quadratic ha (φ s)) basis) := by
  let f : (polarizedDomain (φ s) (conjugate_quadratic ha (φ s)) basis).D ≃ₜ RealStructures a d :=
    (r).symm
  refine ⟨f,?_⟩
  intro g L x
  apply (e).injective
  funext j
  by_cases h : j = s
  · subst j
    apply mulVec_injective_of_isUnit R.isUnit
    rw [← variable_formula ha d b φ ext pos s definite basis,move_at_variable ha,
      move_at_variable ha,← variable_formula ha d b φ ext pos s definite basis]
    have cancel (A : (polarizedDomain (φ s) (conjugate_quadratic ha (φ s)) basis).D) :
        r (f A) = (show Structures from A) := (r).apply_symm_apply A
    rw [cancel,cancel]
    exact action_formula (φ s) (conjugate_quadratic ha (φ s)) basis g L _
  exact move_at_definite ha d b φ ext pos s g (f L) (f (g • L)) x h definite

end
end ACSP.Picard.Sim.PEL

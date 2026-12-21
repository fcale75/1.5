import ACSP.PELRealAction

/-! # Restriction to the unique indefinite place in Witt coordinates -/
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

omit [Fact (∀ (r : F), r ^ 2 ≠ a + 0 * r)] [DecidableEq J] in
include ext basis in
theorem witt_at (x y : V) :
    pair (Geometric.onColumns R x) (Geometric.onColumns R y) = herm (C s) x y := by
  apply pair_in_basis
  rw [basis,form_at (ext s)]

def toVariable (ha : ∀ ν : F →+* ℝ, ν a < 0)
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j δ).im)
    (s : J) (definite : ∀ j, j ≠ s → ∀ i, 0 < real b j (Units.val (d i)))
    {R : GL (Fin 3) ℂ} (basis : pullForm R (witt (1:ℂ)) = (φ s).mapMatrix (diagonalForm a d)) :
    RealStructures a d ≃ₜ Structures :=
  ((realComponents d b φ ha ext pos).trans
    (atVariablePlace (root_pure ha φ) pos (scalar_spanning b φ ext pos) s definite)).trans
      (wittEquiv (Geometric.onColumns R) (witt_at d b φ ext s basis))

theorem component_real (L : RealStructures a d) (x : T) (j : J) :
    component (realComponents d b φ ha ext pos L).val j (e x j) = e (L.val x) j := by
  rw [(realComponents d b φ ha ext pos L).property.component_apply (scalar_spanning b φ ext pos)]
  change e (L.val ((e).symm (e x))) j = _
  rw [LinearEquiv.symm_apply_apply]

theorem variable_formula (L : RealStructures a d) (x : T) :
    (toVariable d b φ ha ext pos s definite basis L).val (R.val *ᵥ e x s) =
      R.val *ᵥ e (L.val x) s := by
  let r := Geometric.onColumns R
  change r (component (realComponents d b φ ha ext pos L).val s (r.symm (r (e x s)))) = _
  rw [r.symm_apply_apply,component_real]
  rfl

include ha definite in
theorem definite_formula (L : RealStructures a d) (x : T) {j : J} (ne : j ≠ s) :
    e (L.val x) j = ι • e x j := by
  rw [← component_real ha d b φ ext pos]
  have h := (realComponents d b φ ha ext pos L).property.restrict_place
    (root_pure ha φ) pos (scalar_spanning b φ ext pos) j
  rw [definite_unique _ (definite j ne) h]
  rfl

end
end ACSP.Picard.Sim.PEL

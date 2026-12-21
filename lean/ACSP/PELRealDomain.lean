import ACSP.PELPlaceAssembly
import ACSP.PELPolarization
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # The space of complex structures on the real extension of the rational vector space -/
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

abbrev RealStructures (a : F) [Fact (∀ r : F, r^2 ≠ a + 0*r)] (d : Fin 3 → Fˣ) :=
  let H := (pairing (QuadraticAlgebra.omega : QuadraticAlgebra F a 0) (diagonalForm a d)).baseChange ℝ
  {L : (ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) → (ℝ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)) //
    IsLinearMap ℝ L ∧ (∀ z x, L (act z x) = act z (L x)) ∧
    (∀ x, L (L x) = -x) ∧ (∀ x y, H (L x) (L y) = H x y) ∧ ∀ x, x ≠ 0 → 0 < H x (L x)}

include ext pos in
theorem scalar_spanning : ScalarSpanning φ := by
  intro z p h add
  obtain ⟨t,ht⟩ := onto_real b φ ext pos (fun j _ => z j)
  suffices p (fun j => (embed φ).liftBaseChange ℝ t j 0) by simpa only [ht] using this
  clear ht
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    rw [map_add]
    exact add _ _ ht hu
  | tmul r x =>
    rw [LinearMap.liftBaseChange_tmul]
    exact h r (x 0)

include ha in
omit [Fintype J] in
theorem root_pure (j : J) : (φ j δ).re = 0 := by
  have r := congrArg Complex.re (conjugate_quadratic ha (φ j) δ)
  rw [root_star,map_neg,Complex.neg_re,Complex.conj_re] at r
  linarith

def realCoordinates (ext : ∀ j, extendsReal (φ j) (real b j))
    (pos : ∀ j, 0 < (φ j δ).im) : (T) ≃ₗ[ℝ] (W) :=
  LinearEquiv.ofBijective _ (real_bijective b φ ext pos)

local notation "e" => realCoordinates b φ ext pos

theorem realCoordinates_act (z : E) (x : T) :
    e (act z x) = scalePlaces (fun j => φ j z) (e x) :=
  funext fun j => funext fun i => act_component φ z x j i

include ha in
theorem realCoordinates_form (x y : T) : B x y = realPair C U (e x) (e y) :=
  trace_extension ha d b φ ext x y

theorem continuous_realCoordinates : Continuous (e : (T) → (W)) :=
  IsModuleTopology.continuous_of_linearMap (e).toLinearMap

theorem continuous_realCoordinates_symm : Continuous ((e).symm : (W) → (T)) := by
  have := IsModuleTopology.isTopologicalAddGroup ℝ (T)
  exact (e).symm.toLinearMap.continuous_of_finiteDimensional

end
end ACSP.Picard.Sim.PEL

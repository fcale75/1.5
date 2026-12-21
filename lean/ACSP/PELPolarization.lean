import ACSP.PELRealTrace

/-! # The polarization with its action of the CM field -/
namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Shear
open scoped Matrix TensorProduct
noncomputable section
variable {K : Type} [Field K] [StarRing K] [NumberField K]
local notation "V" => Fin 3 → K
local notation "T" => ℝ ⊗[ℚ] (Fin 3 → K)

def act (z : K) : Module.End ℝ (T) :=
  LinearMap.baseChange ℝ (((LinearMap.lsmul K (V)) z).restrictScalars ℚ)

/-- The rational and archimedean linear algebra of the PEL datum. -/
def Polarized (H : Mat K) : Prop :=
  (∀ z : K, z ≠ 0 → 0 < Algebra.trace ℚ K (z * star z)) ∧
  ∃ B : LinearMap.BilinForm ℚ (V), B.IsAlt ∧ B.Nondegenerate ∧
    (∀ z : K, ∀ x y : V, B (z • x) y = B x (star z • y)) ∧
    (∀ g : Pairs K, g ∈ GU H ↔ ∀ x y : V, B (g.2.val *ᵥ x) (g.2.val *ᵥ y) = g.1.val * B x y) ∧
    ∃ L : Module.End ℝ (T), (∀ x, L (L x) = -x) ∧
      (∀ z x, L (act z x) = act z (L x)) ∧
      (∀ x y, B.baseChange ℝ (L x) (L y) = B.baseChange ℝ x y) ∧
      ∀ x, x ≠ 0 → 0 < B.baseChange ℝ x (L x)

end
end ACSP.Picard.Sim.PEL

namespace ACSP.Picard.Sim.PEL
open Matrix NumberField Hermitian.QuaternionModel NegativeLines QuadraticAlgebra
open scoped Matrix ComplexConjugate
noncomputable section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a : F} [Fact (∀ r : F, r^2 ≠ a + 0*r)]
local notation "E" => QuadraticAlgebra F a 0
local notation "δ" => (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)
local instance : NumberField E := NumberField.of_module_finite F E
variable (ha : ∀ ν : F →+* ℝ, ν a < 0) (d : Fin 3 → Fˣ)

open Inversion.Index Module
open scoped TensorProduct
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j)) (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "V" => Fin 3 → QuadraticAlgebra F a 0
local notation "W" => J → Fin 3 → ℂ

local notation "T" => ℝ ⊗[ℚ] (V)

omit [IsTotallyReal F] [Fintype J] in
theorem act_component (z : E) (x : T) (j : J) (i : Fin 3) :
    (embed φ).liftBaseChange ℝ (act z x) j i = φ j z * (embed φ).liftBaseChange ℝ x j i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy,mul_add]
  | tmul r x =>
    rw [act,LinearMap.baseChange_tmul,LinearMap.liftBaseChange_tmul,
      LinearMap.liftBaseChange_tmul]
    change (r:ℂ) * φ j (z * x i) = φ j z * ((r:ℂ) * φ j (x i))
    rw [map_mul,mul_left_comm]

include ha ext pos in
theorem polarization (σ : F →+* ℝ) : Polarized (diagonalForm a d) := by
  have herm := diagonal_hermitian ha d σ
  have unit : IsUnit (diagonalForm a d) :=
    (GeneralLinearGroup.map (algebraMap F E) (gramMatrix d)).isUnit
  refine ⟨involution_positive ha b φ ext, pairing δ (diagonalForm a d),
    alternating _ _ root_star herm,nondegenerate _ _ root_nonzero root_star herm unit,
    balanced _ _,mem_iff _ _ root_nonzero,?_⟩
  let e := LinearEquiv.ofBijective _ (real_bijective b φ ext pos)
  let c := fun j i => real b j (d i).val
  let L := e.symm.toLinearMap.comp (((structureMap c).restrictScalars ℝ).comp e.toLinearMap)
  have value (x : T) : e (L x) = structureMap c (e x) :=
    e.apply_symm_apply (structureMap c (e x))
  have scalar (z : E) (x : T) (j : J) (i : Fin 3) :
      e (act z x) j i = φ j z * e x j i := act_component φ z x j i
  have trace (x y : T) : LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d)) x y =
      realPair c (fun j => φ j δ) (e x) (e y) := trace_extension ha d b φ ext x y
  refine ⟨L,fun x => e.injective ?_,fun z x => e.injective ?_,fun x y => ?_,fun x hx => ?_⟩
  · rw [value,value,structure_square,map_neg]
  · rw [value]
    funext j i
    rw [scalar,value]
    change phase (c j i) * e (act z x) j i = φ j z * (phase (c j i) * e x j i)
    rw [scalar,mul_left_comm]
  · rw [trace,trace,value,value,structure_preserves]
  rw [trace,value]
  exact structure_positive c _ (fun j i => (map_ne_zero _).mpr (d i).ne_zero)
    pos _ ((map_ne_zero_iff _ e.injective).mpr hx)

end
end ACSP.Picard.Sim.PEL

import ACSP.PELRootWeight

/-! # A polarized point diagonal in all chosen complex embeddings -/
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
variable {J : Type} [Fintype J] (b : Basis J ℚ F) (φ : J → (QuadraticAlgebra F a 0 →+* ℂ))
    (ext : ∀ j, extendsReal (φ j) (real b j))
    (pos : ∀ j, 0 < (φ j (QuadraticAlgebra.omega : QuadraticAlgebra F a 0)).im)
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "C" => (fun j i => real b j (Units.val (d i)))
local notation "U" => (fun j => φ j δ)
local notation "B" => LinearMap.BilinForm.baseChange ℝ (pairing δ (diagonalForm a d))
local notation "e" => realCoordinates b φ ext pos
open Geometric
open scoped Classical
local notation "Emb" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ
local notation "Idx" => ((QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ) × Fin 3
local notation "pol" => LinearMap.BilinForm.baseChange ℂ (pairing δ (diagonalForm a d))
local notation "coords" => vectorComponents (AlgHom.card ℚ (QuadraticAlgebra F a 0) ℂ)

local notation "extend" => IsScalarTower.toAlgHom ℚ ℝ ℂ

omit [IsTotallyReal F] [Fintype J] in
theorem component_extension (x : T) (j : J) (i : Fin 3) :
    coords (changeVector extend a x) ((φ j).toRatAlgHom,i) =
      (embed φ).liftBaseChange ℝ x j i := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,hx,hy]
  | tmul r x =>
    change coords ((r:ℂ) ⊗ₜ[ℚ] x) _ = _
    rw [vectorComponents_tmul,LinearMap.liftBaseChange_tmul,Pi.smul_apply,Pi.smul_apply]
    change (r:ℂ) * φ j (x i) = r • φ j (x i)
    rw [Complex.real_smul]

include ha ext pos in
theorem diagonal_phases :
    ∃ L : RealStructures a d, ∀ j, PhaseBlock d L (φ j).toRatAlgHom (C j) := by
  have hp : PolarizesAll φ C U (structureMap C) := by
    refine ⟨((structureMap C).restrictScalars ℝ).isLinear,?_,structure_square _,
      structure_preserves _ _,structure_positive _ _
        (fun j i => (map_ne_zero _).mpr (d i).ne_zero) pos⟩
    intro z x
    funext j i
    change phase (C j i) * (φ j z * x j i) = φ j z * (phase (C j i) * x j i)
    rw [mul_left_comm]
  let L := joinStructure d b φ ha ext pos ⟨_,hp⟩
  have value (v : T) : e (L.val v) = structureMap C (e v) :=
    (e).apply_symm_apply _
  refine ⟨L,?_⟩
  intro j i x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,hx,hy,mul_add]
  | tmul r x =>
    rw [extend_vector ℂ extend r x,map_smul,map_smul,map_smul,Pi.smul_apply,
      Pi.smul_apply,smul_eq_mul,smul_eq_mul,structureOver_real,
      component_extension,component_extension]
    change r * e (L.val _) j i = _ * (r * e _ j i)
    rw [value]
    exact mul_left_comm _ _ _

end
end ACSP.Picard.Sim.PEL


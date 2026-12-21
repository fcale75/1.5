import ACSP.PELTwoDirections
import ACSP.PELDifferentialAction
import ACSP.PELRealOrbit

/-! # Conjugation preserves the positive weight space -/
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

variable (L : RealStructures a d)
local notation "CC" => ℂ ⊗[ℝ] ℂ
local notation "W" => ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0)
local notation "X₀" => Module.End ℂ (ℂ ⊗[ℚ] (Fin 3 → QuadraticAlgebra F a 0))
local notation "J₀" => structureOver d L ℂ
local notation "P₀" => pelTangent (a := a) d ℂ
open scoped Classical
local notation "Emb" => (QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ
local notation "Idx" => ((QuadraticAlgebra F a 0) →ₐ[ℚ] ℂ) × Fin 3
local notation "pol" => LinearMap.BilinForm.baseChange ℂ (pairing δ (diagonalForm a d))
local notation "coords" => vectorComponents (AlgHom.card ℚ (QuadraticAlgebra F a 0) ℂ)

local notation "base" => (IsScalarTower.toAlgHom ℚ ℝ ℂ)
variable (N : RealStructures a d)

theorem conjugate_structure_complex (g : groupOver ℝ a d) (h : Conjugates d L N g) (x : W) :
    structureOver d N ℂ ((pelAction ℂ a d (pushGroup d base a g)).2 x) =
      (pelAction ℂ a d (pushGroup d base a g)).2 (J₀ x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | tmul b v =>
    rw [extend_vector ℂ base b v,map_smul,map_smul,map_smul,map_smul,
      ← pelAction_natural,structureOver_real,structureOver_real,← pelAction_natural,h]

theorem tangent_conj (g : groupOver ℂ a d) {X : X₀} (hX : X ∈ P₀) :
    (pelAction ℂ a d g).2.conj X ∈ P₀ := by
  obtain ⟨k,hk⟩ := differential_surjective d (⟨X,hX⟩ : P₀)
  suffices (pelAction ℂ a d g).2.conj X = (differential d (tangentConjugate d g k)).val by
    rw [this]
    exact Subtype.property _
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (pelAction ℂ a d g).2.surjective x
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,differential_conjugate,hk]

theorem positive_conj (g : groupOver ℂ a d)
    (h : ∀ x, structureOver d N ℂ ((pelAction ℂ a d g).2 x) = (pelAction ℂ a d g).2 (J₀ x))
    {X : X₀} (hX : X ∈ positiveTangent d L) :
    (pelAction ℂ a d g).2.conj X ∈ positiveTangent d N := by
  refine ⟨tangent_conj d g hX.1,eigen_weight d N _ ι _ ?_ positive_ratio⟩
  intro x
  obtain ⟨y,rfl⟩ := (pelAction ℂ a d g).2.surjective x
  obtain ⟨e₁,e₂⟩ := positive_direction d L hX.2 y
  simp only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,h,e₁,e₂,map_smul,and_self]

theorem conjugate_dimension_le (g : groupOver ℝ a d) (h : Conjugates d L N g) :
    finrank ℂ (positiveTangent d L) ≤ finrank ℂ (positiveTangent d N) := by
  let G := pushGroup d base a g
  let A := (pelAction ℂ a d G).2
  let f := (A.conj.toLinearMap.comp (positiveTangent d L).subtype).codRestrict
    (positiveTangent d N) (fun X => positive_conj d L N G (conjugate_structure_complex d L N g h) X.property)
  suffices Function.Injective f from LinearMap.finrank_le_finrank_of_injective this
  intro X Y e
  exact Subtype.ext (A.conj.injective (congrArg Subtype.val e))

end
end ACSP.Picard.Sim.PEL


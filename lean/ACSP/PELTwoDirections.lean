import ACSP.PELPhaseSeparation

/-! # Exactly two independent directions at the diagonal point -/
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
variable (σ : F →+* ℝ) (neg : σ (d 0).val < 0) (pos : ∀ i, i ≠ 0 → 0 < σ (d i).val)
    (other : ∀ ν : F →+* ℝ, ν ≠ σ → ∀ i, 0 < ν (d i).val)
local notation "tgt" => positiveTangent d L

variable {τ : QuadraticAlgebra F a 0 →ₐ[ℚ] ℂ} (hτ : extendsReal τ.toRingHom σ)
    (blk : PhaseBlock d L τ (fun i => σ (d i).val))

include hτ blk neg pos other in
theorem twoEntries_injective (diag : DiagonalPoint d L) :
    Function.Injective (twoEntries d L τ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro X hx
  apply Subtype.ext
  apply phase_separates d L X.property
  intro ν
  by_cases e : ν = σ
  · subst ν
    refine ⟨τ,hτ,?_⟩
    intro i j
    by_contra nz
    obtain ⟨hi,hj⟩ := phase_entry d L blk X.property nz
    by_cases e : i = 0
    · subst i
      cases j using Fin.cases with
      | zero => exact hj neg
      | succ k => exact nz (congrFun hx k)
    exact (pos i e).not_gt hi
  obtain ⟨υ,he,b⟩ := diag ν
  refine ⟨υ,he,?_⟩
  intro i j
  by_contra nz
  exact (other ν e i).not_gt (phase_entry d L b X.property nz).1

omit [IsTotallyReal F] in
include blk neg pos in
theorem twoEntries_surjective : Function.Surjective (twoEntries d L τ) := by
  have op (j : Fin 2) : rootOperator d (τ,0) (τ,j.succ) ∈ tgt :=
    rootOperator_weight d L blk neg (pos _ (Fin.succ_ne_zero j))
  let Y (j : Fin 2) : tgt := ⟨_,op j⟩
  have col (i j : Fin 2) : twoEntries d L τ (Y i) j = if i = j then 1 else 0 := by
    change coords (rootOperator d (τ,0) (τ,i.succ) (cmVector (τ,0))) (τ,j.succ) = _
    rw [rootOperator_column d (show (τ,(0:Fin 3)).1 = (τ,i.succ).1 from rfl)]
    by_cases e : i = j
    · subst i
      rw [cmVector_self,ite_eq_left rfl]
    rw [cmVector_other (show (τ,j.succ) ≠ (τ,i.succ) from
      fun he => e (Fin.succ_injective _ (congrArg Prod.snd he.symm))),ite_eq_right e]
  intro v
  refine ⟨∑ i : Fin 2, v i • Y i,?_⟩
  funext j
  rw [map_sum,Finset.sum_apply]
  simp [col]

include neg pos other in
theorem diagonal_dimension (diag : DiagonalPoint d L) : finrank ℂ (tgt) = 2 := by
  obtain ⟨υ,hu,h⟩ := diag σ
  let e := LinearEquiv.ofBijective (twoEntries d L υ)
    ⟨twoEntries_injective d L σ neg pos other hu h diag,twoEntries_surjective d L σ neg pos h⟩
  rw [e.finrank_eq,finrank_pi,Fintype.card_fin]

end
end ACSP.Picard.Sim.PEL


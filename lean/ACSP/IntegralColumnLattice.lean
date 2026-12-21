import ACSP.TwoAdicBallLattice

/-! # The integral columns and their images under rational linear equivalence -/
namespace ACSP.TwoLines.LatticeAtTwo
open Module Matrix OddDivision Hecke
open scoped Matrix
noncomputable section
local notation "Z₂" => ℤ_[2]
local notation "Q₂" => ℚ_[2]

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ_[2] V] [Module ℚ_[2] W] [Module ℤ_[2] V] [Module ℤ_[2] W]
    [IsScalarTower ℤ_[2] ℚ_[2] V] [IsScalarTower ℤ_[2] ℚ_[2] W]

theorem image_lattice (Λ : Submodule Z₂ V) (h : Submodule.IsLattice Q₂ Λ)
    (f : V ≃ₗ[Q₂] W) :
    Submodule.IsLattice Q₂ (Λ.map (f.toLinearMap.restrictScalars Z₂)) := by
  refine ⟨h.fg.map _,?_⟩
  have eq : (Λ.map (f.toLinearMap.restrictScalars Z₂) : Set W) = f.toLinearMap '' (Λ : Set V) := rfl
  rw [eq,← Submodule.map_span, h.span_eq_top,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr f.surjective

variable (E : Type) [NormedField E] [NormedAlgebra ℚ_[2] E] [IsUltrametricDist E]
    [Module ℤ_[2] (Fin 2 → E)] [IsScalarTower ℤ_[2] ℚ_[2] (Fin 2 → E)]

def integralColumns : Submodule Z₂ (Fin 2 → E) where
  carrier := {x | ∀ i, ‖x i‖ ≤ 1}
  zero_mem' := fun _ => by simp
  add_mem' := fun {x y} hx hy i =>
    (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans (max_le (hx i) (hy i))
  smul_mem' := by
    intro a x hx i
    rw [← IsScalarTower.algebraMap_smul Q₂,PadicInt.algebraMap_apply,Pi.smul_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.property).trans (hx i)

theorem integralColumns_lattice [FiniteDimensional Q₂ E] :
    Submodule.IsLattice Q₂ (integralColumns E) := by
  apply ball_lattice
  intro v
  exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).symm

def integralColumnsEquiv : (Fin 2 → order E) ≃+ integralColumns E where
  toFun x := ⟨fun i => (x i).val,fun i => (x i).property⟩
  invFun v i := ⟨v.val i,v.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end
end ACSP.TwoLines.LatticeAtTwo

import ACSP.BlockDiagonal

/-!
# The unitary equations in two by two blocks

On a block of size two the adjugate is linear and reverses
multiplication. On the quadratic algebra it is conjugation.
Consequently the equations for a unitary similitude are closed
conditions in the ambient matrix group.
-/
namespace ACSP.Picard.Sim.Away
open Matrix Shear
open scoped Matrix
noncomputable section
namespace Pairing
variable {R G : Type} [CommRing R] [Group G]
local notation "M" => Matrix (Fin 2) (Fin 2) R
local notation "B" => Mat (Matrix (Fin 2) (Fin 2) R)

def adj : M →+ M where
  toFun := Matrix.adjugate
  map_zero' := by simp
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two,add_comm]

def dual (X : B) : B := fun i j => adj (X j i)

theorem dual_one : dual (1 : B) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp [dual,adj]
  simp [dual,h,Ne.symm h]

theorem dual_mul (X Y : B) : dual (X * Y) = dual Y * dual X := by
  apply Matrix.ext
  intro i j
  simp only [dual,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun l _ => adjugate_mul_distrib (X j l) (Y l i)

variable (μ : G →* Rˣ) (X : G →* GL (Fin 3) (Matrix (Fin 2) (Fin 2) R))
    (P H : Mat (Matrix (Fin 2) (Fin 2) R))

theorem pull_mul (g h : G) (e : dual (X g).val * H * (X g).val = (μ g).val • H) :
    dual (X (g*h)).val * H * (X (g*h)).val =
      (μ g).val • (dual (X h).val * H * (X h).val) := by
  rw [map_mul,Units.val_mul,dual_mul,← mul_assoc _ (X g).val,
    mul_assoc _ _ H,mul_assoc _ _ (X g).val,e,Matrix.mul_smul,Matrix.smul_mul]

def subgroup : Subgroup G where
  carrier := {g | Commute (X g).val P ∧ dual (X g).val * H * (X g).val = (μ g).val • H}
  one_mem' := by simp [dual_one]
  mul_mem' := by
    intro g h hg hh
    exact ⟨by rw [map_mul,Units.val_mul]; exact hg.1.mul_left hh.1,
      by rw [pull_mul μ X H g h hg.2,hh.2,map_mul,Units.val_mul,mul_smul]⟩
  inv_mem' := by
    intro g hg
    refine ⟨by rw [map_inv]; exact hg.1.units_inv_left,?_⟩
    have e := congrArg (fun Y : B => ((μ g)⁻¹).val • Y) (pull_mul μ X H g g⁻¹ hg.2)
    rw [mul_inv_cancel,map_one,Units.val_one,dual_one,one_mul,mul_one,
      ← mul_smul,Units.inv_mul,one_smul] at e
    rw [map_inv μ]
    exact e.symm

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]

theorem dual_continuous : Continuous (dual (R := R)) := by
  refine continuous_matrix fun i j => continuous_matrix fun k l => ?_
  fin_cases k <;> fin_cases l <;> simp [dual,adj,adjugate_fin_two] <;> fun_prop

theorem closed [T2Space R] (m : Continuous fun g => (μ g).val)
    (x : Continuous fun g => (X g).val) : IsClosed (subgroup μ X P H : Set G) := by
  exact (isClosed_eq (x.mul continuous_const) (continuous_const.mul x)).inter
    (isClosed_eq (((dual_continuous.comp x).mul continuous_const).mul x)
      (m.smul continuous_const))

end Pairing

end
end ACSP.Picard.Sim.Away

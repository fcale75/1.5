import ACSP.DivisionOrder
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A stable lattice for a compact group

Choose columns among the orbits of all the standard basis vectors,
maximizing the absolute value of the determinant. Replacing one
column by a translate of any other column cannot increase the
determinant. Cramer's rule gives the required bound on every entry.
-/
namespace ACSP.Hecke
open Matrix OddDivision
noncomputable section
variable {G K I : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedField K]
    [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I K

theorem maximal_columns (S : Set (I → K)) (cp : IsCompact S)
    (std : ∀ j, (fun i => (1 : Mat) i j) ∈ S) :
    ∃ b : GL I K, (∀ j, (fun i => b.val i j) ∈ S) ∧
      ∀ A : Mat, (∀ j, (fun i => A i j) ∈ S) → ‖A.det‖ ≤ ‖b.val.det‖ := by
  let C : (I → I → K) → Mat := fun x => Matrix.of fun i j => x j i
  have cont : Continuous C :=
    continuous_matrix (fun i j => (continuous_apply i).comp (continuous_apply j))
  have compact := isCompact_univ_pi (s := fun _ : I => S) (fun _ => cp)
  let e := fun j i => (1 : Mat) i j
  have he : e ∈ Set.univ.pi (fun _ : I => S) := fun j _ => std j
  obtain ⟨x,hx,mx⟩ := compact.exists_isMaxOn ⟨e,he⟩ cont.matrix_det.norm.continuousOn
  have nz : (C x).det ≠ 0 := by
    have le : ‖(1 : Mat).det‖ ≤ ‖(C x).det‖ := mx he
    intro h
    rw [h,det_one,norm_one,norm_zero] at le
    exact not_le_of_gt zero_lt_one le
  exact ⟨GeneralLinearGroup.mkOfDetNeZero (C x) nz,fun j => hx j (Set.mem_univ _),
    fun A h => mx (a := fun j i => A i j) (fun j _ => h j)⟩

variable (ρ : G →* GL I K) (cont : ∀ i j, Continuous (fun g => (ρ g).val i j))

include cont in
theorem bounded_conjugate :
    ∃ b : GL I K, ∀ g : G, ∀ i j, ‖(b⁻¹ * ρ g * b).val i j‖ ≤ 1 := by
  let S := ⋃ j : I, Set.range fun g : G => fun i => (ρ g).val i j
  have compact : IsCompact S := isCompact_iUnion (fun j =>
    isCompact_range (continuous_pi (fun i => cont i j)))
  obtain ⟨b,hb,top⟩ := maximal_columns S compact (fun j =>
    Set.mem_iUnion.mpr ⟨j,1,by simp only [map_one,Units.val_one]⟩)
  refine ⟨b,fun g i j => ?_⟩
  let A := (b⁻¹ * ρ g * b).val
  have prod : b.val * A = (ρ g * b).val := by
    change (b * (b⁻¹ * ρ g * b)).val = _
    rw [← mul_assoc,mul_inv_cancel_left]
  have moved : (fun k => (ρ g * b).val k j) ∈ S := by
    obtain ⟨l,h,r⟩ := Set.mem_iUnion.mp (hb j)
    refine Set.mem_iUnion.mpr ⟨l,g*h,?_⟩
    funext k
    change (ρ (g*h)).val k l = _
    rw [map_mul,Units.val_mul,Units.val_mul,Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun t _ => congrArg ((ρ g).val k t * ·) (congrFun r t))
  let c := fun t => A t j
  have col : (fun k => ∑ t, c t • b.val k t) = (fun k => (ρ g * b).val k j) := by
    rw [← prod]
    funext k
    simp only [Matrix.mul_apply,c,smul_eq_mul,mul_comm]
  have le := top (b.val.updateCol i (fun k => ∑ t, c t • b.val k t)) (by
    intro l
    by_cases e : l = i
    · subst l
      simpa only [col,Matrix.updateCol_apply,ite_true] using moved
    simpa only [Matrix.updateCol_apply,e,↓reduceIte] using hb l)
  rw [det_updateCol_sum,smul_eq_mul,norm_mul] at le
  have pos := norm_pos_iff.mpr (GeneralLinearGroup.det b).ne_zero
  exact (mul_le_mul_iff_left₀ pos).mp (by rw [one_mul]; exact le)

end
end ACSP.Hecke

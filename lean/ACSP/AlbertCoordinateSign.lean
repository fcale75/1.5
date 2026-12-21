import ACSP.AlbertOrbitSpan

/-! # Projecting onto an off-diagonal entry by the coordinate involutions -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian
open scoped Matrix Quaternion
noncomputable section
variable {K O : Type} [NontriviallyNormedField K] [CharZero K]
    [NormedEntries O] [NormedSpace K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O]
    {d : Kˣ} {S : ScalarStar K O}
local notation "G" => automorphisms (weights d) S
local notation "J" => space (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))
local notation "W" => weights d

variable (l : Fin 3)
local notation "s" => signMap (e l)

set_option maxHeartbeats 900000 in
theorem coordinate_entry (x : J) (i j : Fin 3) :
    (s x).val i j = if i = l ↔ j = l then x.val i j else -x.val i j := by
  rw [signMap_apply,signAction_val]
  simp only [Coordinates.symmetry,Coordinates.peirce,Matrix.add_apply,Matrix.sub_apply,
    Matrix.mul_apply,Fin.sum_univ_three]
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [e_val]

theorem coordinate_twice (x : J) : s (s x) = x := by
  apply Subtype.ext
  ext i j
  rw [coordinate_entry,coordinate_entry]
  split <;> simp

theorem coordinate_sq (x : J) : s (sq x) = sq (s x) := by
  apply Subtype.ext
  ext i j
  rw [coordinate_entry]
  change (if i = l ↔ j = l then (x.val * x.val) i j else -(x.val * x.val) i j) =
    ((s x).val * (s x).val) i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  by_cases a : i = l ↔ j = l
  · rw [ite_eq_left a]
    apply Finset.sum_congr rfl
    intro k _
    rw [coordinate_entry,coordinate_entry]
    split_ifs <;> simp_all
  rw [ite_eq_right a,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [coordinate_entry,coordinate_entry]
  split_ifs <;> simp_all
  tauto

def coordinate_sign : G :=
  ⟨{ toLinearMap := s
     invFun := s
     left_inv := coordinate_twice l
     right_inv := coordinate_twice l },coordinate_sq l⟩



theorem coordinate_formula (p : J) (i j : Fin 3) :
    ((coordinate_sign l).val p).val i j =
      if i = l ↔ j = l then p.val i j else -p.val i j :=
  coordinate_entry l p i j

theorem coordinate_fixed (i : Fin 3) : (coordinate_sign l).val (e i) = e i := by
  apply Subtype.ext
  ext j k
  rw [coordinate_formula,e_val]
  by_cases h : j = k
  · simp [h]
  have hz : ¬ (i = j ∧ i = k) := fun t => h (t.1.symm.trans t.2)
  simp [hz]

theorem conjugate_coordinate (g : G) (p : J) :
    ((g * coordinate_sign l * g⁻¹).val p).val =
      Coordinates.symmetry (g.val (e l)).val p.val := by
  change (g.val (signAction (e l) (g.val.symm p))).val = _
  rw [signAction_map,g.val.apply_symm_apply,signAction_val]

end
end ACSP.Cayley.Double.Corner


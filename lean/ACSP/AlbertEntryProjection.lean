import ACSP.AlbertCoordinateSign

/-! # Isolating individual matrix entries in an orbit span -/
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

theorem entry_projection (p : J) (i j : Fin 3) (ne : i ≠ j) :
    let u := p - (coordinate_sign i).val p
    u - (coordinate_sign j).val u = (4:K) • offIn i j ne (p.val i j) := by
  intro u
  apply Subtype.ext
  ext a b
  rw [Submodule.coe_sub,Matrix.sub_apply,coordinate_formula,Submodule.coe_smul_of_tower,
    Matrix.smul_apply,off_val,Matrix.add_apply,lower_entry]
  unfold u
  rw [Submodule.coe_sub,Matrix.sub_apply,coordinate_formula]
  rw [single_apply,single_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    simp [ne,Ne.symm ne]
    module
  by_cases k : j = a ∧ i = b
  · obtain ⟨rfl,rfl⟩ := k
    simp [ne,Ne.symm ne]
    module
  rw [ite_eq_right h,ite_eq_right k,add_zero,smul_zero]
  split_ifs <;> first | exact sub_self _ | simp <;> grind

theorem orbitSpan_entry (N : Subgroup G) [N.Normal] (n : G) (hn : n ∈ N)
    (i j : Fin 3) (ne : i ≠ j) : offIn i j ne ((n.val (e 2)).val i j) ∈ orbitSpan N := by
  let p := n.val (e 2)
  have hp : p ∈ orbitSpan N := Submodule.subset_span ⟨n,hn,rfl⟩
  have sub (x : J) (hx : x ∈ orbitSpan N) (l : Fin 3) :
      x - (coordinate_sign l).val x ∈ orbitSpan N :=
    (orbitSpan N).sub_mem hx (orbitSpan_stable N _ (coordinate_fixed l 2) hx)
  have h := sub _ (sub p hp i) j
  rw [entry_projection p i j ne] at h
  exact ((orbitSpan N).smul_mem_iff (by norm_num : (4:K) ≠ 0)).mp h

end
end ACSP.Cayley.Double.Corner


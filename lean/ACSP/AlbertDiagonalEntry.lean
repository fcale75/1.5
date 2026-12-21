import ACSP.AlbertEntryProjection

/-! # Two independent unit quaternions on an off-diagonal entry -/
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

open Coordinates
variable {D : Type} [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (C : Coordinates K D O)
local notation "H" => gram (D := D) (d:K)

omit [CharZero K] in
include B in
theorem diagonal_units (u : Fin 3 → D) (hu : ∀ i, star (u i) * u i = 1) :
    ∃ g : isometries H, g.val.val = diagonal u := by
  let t := diagonal u
  let w := diagonal (star u)
  have l : w * t = 1 := by
    unfold w t
    rw [diagonal_mul_diagonal,← diagonal_one]
    exact congrArg diagonal (funext hu)
  have r : t * w = 1 := by
    unfold w t
    rw [diagonal_mul_diagonal,← diagonal_one]
    exact congrArg diagonal (funext fun i => (B.comm _).eq.trans (hu i))
  refine ⟨⟨⟨t,w,r,l⟩,?_⟩,rfl⟩
  change tᴴ * H * t = H
  ext i j
  rw [show t = diagonal u from rfl,mul_diagonal,mul_gram,conjTranspose_apply]
  by_cases eq : j = i
  · subst j
    rw [diagonal_apply_eq,smul_mul_assoc,hu]
    fin_cases i <;> simp [gram,Algebra.algebraMap_eq_smul_one]
  rw [diagonal_apply_ne _ eq,star_zero,smul_zero,zero_mul]
  fin_cases i <;> fin_cases j <;> simp_all [gram]

include B in
theorem diagonal_entry (i j : Fin 3) (ne : i ≠ j)
    (x a b : D) (ha : star a * a = 1) (hb : star b * b = 1) :
    ∃ h : G, h.val (e 2) = e 2 ∧
      h.val (offIn i j ne (C.incl x)) = offIn i j ne (C.incl (a*x*b)) := by
  let u := fun l => if l = i then a else if l = j then star b else 1
  have ui : u i = a := ite_eq_left rfl
  have uj : u j = star b := by simp [u,ne.symm]
  have hu (l : Fin 3) : star (u l) * u l = 1 := by
    unfold u
    split_ifs <;> simp [ha,(B.comm b).eq.trans hb]
  obtain ⟨g,hg⟩ := diagonal_units (d := d) B u hu
  refine ⟨C.subgroup B d S g,?_,?_⟩
  · apply Local.diagonal_action C B g u hg
    · intro l m
      by_cases h : l = 2 ∧ m = 2
      · obtain ⟨rfl,rfl⟩ := h
        simp [e_val,C.unit]
      simp only [e_val,single_apply]
      rw [ite_eq_right (by tauto : ¬ (2 = l ∧ 2 = m)),map_zero]
      simp
    intro l
    fin_cases l <;> simp [column,last,e_val]
  apply Local.diagonal_action C B g u hg
  · intro l m
    simp only [off_val,Matrix.add_apply,single_apply]
    by_cases h : i = l ∧ j = m
    · obtain ⟨rfl,rfl⟩ := h
      simp [ne.symm,C.pair_incl,ui,uj,mul_assoc,(B.comm b).eq.trans hb]
    by_cases k : j = l ∧ i = m
    · obtain ⟨rfl,rfl⟩ := k
      simp [ne,lower,C.incl_star,C.pair_incl,ui,uj,mul_assoc,ha]
    simp [h,k]
  have zero (y : D) : C.last (offIn i j ne (C.incl y) : J).val = 0 := by
    ext l m
    simp only [last,Matrix.of_apply,off_val,Matrix.add_apply,single_apply,lower,C.incl_star]
    split_ifs <;> simp [C.pair_incl]
  intro l
  rw [zero,zero]
  fin_cases l <;> simp [column]

end
end ACSP.Cayley.Double.Corner


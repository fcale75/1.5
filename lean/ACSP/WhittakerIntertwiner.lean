import ACSP.WhittakerCharacter
import ACSP.WhittakerReflection

/-! # Intertwining the character forces the two diagonal entries to be close -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}
variable {ψ : P →+ Additive ℂˣ}
    (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1)

theorem unit_of_near {a : P} (h : ‖a-1‖ < 1) : ‖a‖ = 1 := by
  have e : ‖a-1‖ < ‖(1:P)‖ := by rwa [norm_one]
  simpa using (norm_add_eq_max_of_norm_ne_norm e.ne).trans (max_eq_right e.le)

include small in
theorem depth_pair (g : G) (z : P)
    (h : ∀ i j, ‖z * g.val i j‖ ≤ ‖r.val‖) :
    ∃ u v : depth r small, u.val * g = g * v.val ∧
      u.val.val 0 1 = z*g.val 0 0 ∧ v.val.val 0 1 = z*g.val 1 1 := by
  have b : ‖1 + z*g.val 1 0 - 1‖ ≤ ‖r.val‖ := by simpa using h 1 0
  let t : Pˣ := Units.mk0 (1 + z*g.val 1 0)
    (norm_pos_iff.mp (by rw [unit_of_near (b.trans_lt small)]; exact zero_lt_one))
  let u := torus 1 t * upper (z*g.val 0 0)
  let v := upper (z*g.val 1 1) * torus t 1
  have eu : u.val = !![1,z*g.val 0 0;0,t.val] := by
    unfold u
    rw [Units.val_mul,torus_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,upper]
  have ev : v.val = !![t.val,z*g.val 1 1;0,1] := by
    unfold v
    rw [Units.val_mul,torus_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,upper]
  have hu : u ∈ depth r small := by
    apply depth_entries.mpr
    rw [eu]
    exact ⟨by simp,h 0 0,by simp,b⟩
  have hv : v ∈ depth r small := by
    apply depth_entries.mpr
    rw [ev]
    exact ⟨b,h 1 1,by simp,by simp⟩
  refine ⟨⟨u,hu⟩,⟨v,hv⟩,?_,congrArg (fun a : M => a 0 1) eu,congrArg (fun a : M => a 0 1) ev⟩
  change u * g = g * v
  apply Units.ext
  change u.val * g.val = g.val * v.val
  rw [eu,ev]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [t,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem depth_diagonal
    (prim : ∀ a, (∀ t : P, ‖t‖ ≤ 1 → ψ (t*a) = 0) → ‖a‖ ≤ 1)
    (g : G) (support : ∀ u v : depth r small, u.val * g = g * v.val →
      depthChar integral small u = depthChar integral small v)
    (s : P) (ns : s ≠ 0) (maximal : ∀ i j, ‖g.val i j‖ ≤ ‖s‖) :
    ‖(g.val 0 0 - g.val 1 1) / s‖ ≤ ‖r.val‖ := by
  rw [← div_le_one (norm_pos_iff.mpr r.ne_zero),← norm_div]
  apply prim
  intro t ht
  let z := r.val*t/s
  have le (i j) : ‖z*g.val i j‖ ≤ ‖r.val‖ := by
    rw [show z*g.val i j = r.val * (t*(g.val i j/s)) by unfold z; ring,
      norm_mul,norm_mul,norm_div]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_left (by positivity) ht).trans
      ((div_le_one (norm_pos_iff.mpr ns)).mpr (maximal i j)))
  obtain ⟨u,v,e,eu,ev⟩ := depth_pair small g z le
  have eq : ψ (u.val.val 0 1 / r.val^2) = ψ (v.val.val 0 1 / r.val^2) :=
    congrArg Additive.ofMul (support u v e)
  rw [eu,ev] at eq
  rw [show t * ((g.val 0 0 - g.val 1 1)/s/r.val) =
    z*g.val 0 0/r.val^2 - z*g.val 1 1/r.val^2 by
      unfold z
      have := r.ne_zero
      field_simp, map_sub,eq,sub_self]

end
end ACSP.ClassSet.Kirillov

import ACSP.KirillovLaurent

/-! # A smooth vector fixed by the upper unipotent is fixed by SL₂ -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist
noncomputable section
variable {P : Type} [NontriviallyNormedField P]
local notation "G" => GL (Fin 2) P

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {τ : GL (Fin 2) P →* Y ≃ₗ[ℂ] Y} {p : Pˣ}

open Picard Weil Topology Filter

theorem upper_add (a b : P) : upper (a+b) = upper a * upper b := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem upper_zero : upper (0:P) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

theorem upper_det (b : P) : GeneralLinearGroup.det (upper b) = 1 := by
  apply Units.ext
  simp [upper,GeneralLinearGroup.val_det_apply,det_fin_two]

theorem lower_det (b : P) : GeneralLinearGroup.det (lower b) = 1 := by
  apply Units.ext
  simp [lower,GeneralLinearGroup.val_det_apply,det_fin_two]

theorem lower_from_upper (H : Subgroup (G)) (up : ∀ a : P, upper a ∈ H)
    {b : P} (nz : b ≠ 0) (lo : lower b ∈ H) (t : P) : lower t ∈ H := by
  let w := lower b * upper (-b⁻¹) * lower b
  have mem : w ∈ H := H.mul_mem (H.mul_mem lo (up _)) lo
  have e : w.val = !![0,-b⁻¹;b,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [w,upper,lower,Matrix.mul_apply,Fin.sum_univ_two,nz]
  have id : lower t * w = w * upper (-t / b^2) := by
    apply Units.ext
    rw [Units.val_mul (lower t) w,Units.val_mul w _,e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper,lower,Matrix.mul_apply,Fin.sum_univ_two]
    field_simp
  exact (H.mul_mem_cancel_right mem).mp (id.symm ▸ H.mul_mem mem (up _))

theorem special_from_roots (H : Subgroup (G)) (up : ∀ a : P, upper a ∈ H)
    (lo : ∀ a : P, lower a ∈ H) (g : G) (dg : GeneralLinearGroup.det g = 1) : g ∈ H := by
  have diag (d : Pˣ) : torus d⁻¹ d ∈ H := by
    let h := lower (d.val-1) * upper (1:P)
    have e : h.val 1 1 = d.val := by simp [h,lower,upper,Matrix.mul_apply,Fin.sum_univ_two]
    have a := eliminate h d e
    have det : GeneralLinearGroup.det h = 1 := by rw [show h = _ * _ from rfl,map_mul,
      lower_det,upper_det,one_mul]
    rw [det,one_div] at a
    rw [← a]
    exact H.mul_mem (H.mul_mem (up _) (H.mul_mem (lo _) (up _))) (lo _)
  have pivot (x : G) (dx : GeneralLinearGroup.det x = 1) (nz : x.val 1 1 ≠ 0) : x ∈ H := by
    have a := eliminate x (Units.mk0 _ nz) rfl
    rw [dx,one_div] at a
    exact (H.mul_mem_cancel_left (up _)).mp ((H.mul_mem_cancel_right (lo _)).mp
      (a.symm ▸ diag _))
  by_cases zero : g.val 1 1 = 0
  · have nz : g.val 1 0 ≠ 0 := by
      intro z
      have e := congrArg Units.val dg
      simp [GeneralLinearGroup.val_det_apply,det_fin_two,z,zero] at e
    apply (H.mul_mem_cancel_right (up 1)).mp
    apply pivot
    · rw [map_mul,dg,upper_det,one_mul]
    simp [upper,Matrix.mul_apply,Fin.sum_univ_two,zero,nz]
  exact pivot g dg zero

end
end ACSP.ClassSet.Kirillov

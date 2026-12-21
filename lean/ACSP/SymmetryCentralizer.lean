import ACSP.IntegralSymmetry

/-! # The torus as the centralizer of a sign change -/
namespace ACSP.ClassSet.Neighbor
open Matrix SplitCoordinates Sp.Line
noncomputable section
variable {P : Type} [Field P] {O : Subring P}
local notation "G" => GL (Fin 2) P
local notation "J" => scaling P (-1)
local notation "W" => interchange P
local notation "Δ" => GeneralLinearGroup.det
local notation "Z" => GeneralLinearGroup.scalar (Fin 2) (R := P)
local notation "D" => scaling P

theorem scaling_commute (a b : Pˣ) : Commute (D a) (D b) :=
  (Commute.all a b).map (scaling P)

theorem sign_centralizer [CharZero P] {g : G} (c : Commute g J) :
    ∃ a b : Pˣ, g = Z b * D a := by
  have h (i j : Fin 2) := congrArg (fun M : G => M.val i j) c.eq
  have h₁ := h 0 1
  have h₂ := h 1 0
  simp [scaling,dilation,scale,Matrix.mul_apply,Fin.sum_univ_two] at h₁ h₂
  have z₁ : g.val 0 1 = 0 := by linear_combination h₁ / 2
  have z₂ : g.val 1 0 = 0 := by linear_combination -h₂ / 2
  have nz := ((isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
  rw [det_fin_two,z₁,zero_mul,sub_zero] at nz
  let u := Units.mk0 _ (left_ne_zero_of_mul nz)
  let v := Units.mk0 _ (right_ne_zero_of_mul nz)
  refine ⟨u/v,v,?_⟩
  have e := triangular (g := g) (a := u) (b := v) z₂ rfl rfl
  have zero : shear (0 : P) = 1 := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  rwa [z₁,zero_div,zero,one_mul] at e

theorem central_scalar_of_commute [CharZero P] {g : G} (c : ∀ h, Commute g h) :
    ∃ b : Pˣ, g = Z b := by
  obtain ⟨a,b,rfl⟩ := sign_centralizer (c J)
  have w := (c W).eq
  rw [mul_assoc,← mul_assoc W,(central_scalar b W).eq.symm,mul_assoc,mul_right_inj] at w
  have v := congrArg (fun M : G => M.val 0 1) w
  have h : a = 1 := by
    apply Units.ext
    simpa [scaling,dilation,scale,interchange,Matrix.mul_apply,Fin.sum_univ_two] using v
  exact ⟨b,by rw [h,map_one,mul_one]⟩

theorem scalar_integral {b : Pˣ} (s : b.val ∈ O) (t : b.inv ∈ O) :
    integralGL O (Z b) := by
  have ti : (b.val)⁻¹ ∈ O := by rw [← Units.val_inv_eq_inv_val]; exact t
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [GeneralLinearGroup.coe_scalar,Units.inv_eq_val_inv,← map_inv,s,ti]

theorem integral_diagonal {a b : Pˣ} (h : integralGL O (Z b * D a)) :
    b.val ∈ O ∧ b.inv ∈ O ∧ a.val ∈ O ∧ a.inv ∈ O := by
  have entry {u v : Pˣ} (hh : integralGL O (Z v * D u)) : v.val ∈ O := by
    simpa [GeneralLinearGroup.coe_scalar,scaling,dilation,scale,Matrix.mul_apply,
      Fin.sum_univ_two] using hh.1 1 1
  have s := entry h
  have t : b.inv ∈ O := by
    have hh := integral_inverse h
    rw [_root_.mul_inv_rev,← map_inv (scaling P),← map_inv (Z),
      ← (central_scalar b⁻¹ (D a⁻¹)).eq] at hh
    exact entry hh
  have z := scalar_integral s t
  have m := integral_product (integral_inverse z) h
  rw [inv_mul_cancel_left] at m
  exact ⟨s,t,m.1 0 0,m.2 0 0⟩

end
end ACSP.ClassSet.Neighbor

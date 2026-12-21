import ACSP.SymmetryPrimitive

/-! # Recovering the double coset from the two diagonal entries -/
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

theorem scaling_det (a b : Pˣ) : Δ (Z b * D a) = b*(b*a) := by
  rw [map_mul]
  apply Units.ext
  simp [GeneralLinearGroup.val_det_apply,sq,scaling,
    dilation,scale,det_fin_two,mul_assoc]

theorem unit_second {a b π : Pˣ} (det : Δ (Z b * D a) = π)
    (u : b.val ∈ O) (v : b.inv ∈ O) :
    ∃ k : G, integralGL O k ∧ Z b * D a = k * D π := by
  have bi : integralGL O (D b) := scaling_integral u v
  refine ⟨Z b * (D b * D b)⁻¹,
    integral_product (scalar_integral u v) (integral_inverse (integral_product bi bi)),?_⟩
  rw [scaling_det] at det
  rw [← det,← mul_assoc b,map_mul (scaling P),map_mul (scaling P),mul_assoc,
    inv_mul_cancel_left]

theorem swapped (a b : Pˣ) : W * (Z b * D a) * W = Z (b*a) * D a⁻¹ := by
  rw [← mul_assoc,← (central_scalar b W).eq,mul_assoc,mul_assoc,← mul_assoc W]
  change Z b * (W * dilation a * W) = _
  rw [swap_dilation,← mul_assoc,← map_mul,map_inv]
  rfl

theorem swap_square : W * W = (1 : G) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [interchange,Matrix.mul_apply,Fin.sum_univ_two]

theorem diagonal_neighbor {a b π : Pˣ} (det : Δ (Z b * D a) = π)
    (u : (b.val ∈ O ∧ b.inv ∈ O) ∨ ((b*a).val ∈ O ∧ (b*a).inv ∈ O)) :
    ∃ k l : G, integralGL O k ∧ integralGL O l ∧ Z b * D a = k * D π * l := by
  rcases u with h|h
  · obtain ⟨k,hk,e⟩ := unit_second det h.1 h.2
    exact ⟨k,1,hk,integralGL.iff_units.mpr (Subgroup.one_mem _),by rw [mul_one,e]⟩
  have d : Δ (Z (b*a) * D a⁻¹) = π := by
    rw [scaling_det, mul_inv_cancel_right,mul_comm]
    rwa [scaling_det] at det
  obtain ⟨k,hk,e⟩ := unit_second d h.1 h.2
  refine ⟨W*k,W,integral_product (integral_interchange O) hk,integral_interchange O,?_⟩
  rw [mul_assoc W k,← e,← swapped,← mul_assoc,← mul_assoc,swap_square,one_mul,
    mul_assoc,swap_square,mul_one]

end
end ACSP.ClassSet.Neighbor

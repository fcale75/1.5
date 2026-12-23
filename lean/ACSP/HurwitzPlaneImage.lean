import ACSP.HurwitzPlaneAction

/-! # The image consists exactly of the isometries with Hurwitz integral rows -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion Matrix Hermitian Hermitian.QuaternionModel
open scoped Matrix
noncomputable section
local notation "H₀" => hamilton.hermitian signature
local notation "V₀" => Fin 3 → Q
local notation "G₀" => Form.group (hamilton.hermitian signature)

def columnMatrix (g : G₀) := asColumns (rowMatrix g)

theorem columnMatrix_rows (g : G₀) : asRows (columnMatrix g) = rowMatrix g :=
  asRows_asColumns _

theorem columnMatrix_one : columnMatrix 1 = 1 := by
  apply Function.LeftInverse.injective asColumns_asRows
  rw [columnMatrix_rows,rowMatrix_one,asRows_one]

theorem columnMatrix_mul (g h : G₀) : columnMatrix (g*h) = columnMatrix g * columnMatrix h := by
  apply Function.LeftInverse.injective asColumns_asRows
  rw [asRows_mul,columnMatrix_rows,columnMatrix_rows,columnMatrix_rows,rowMatrix_mul]

theorem columnMatrix_isometry (g : G₀) : (columnMatrix g)ᴴ * J * columnMatrix g = J := by
  rw [← asRows_isometry,columnMatrix_rows]
  exact rowMatrix_isometry g

theorem columnMatrix_inv (g : G₀) : adj (columnMatrix g) = columnMatrix g⁻¹ := by
  have e : adj (columnMatrix g) * columnMatrix g = 1 := by
    rw [adj,Matrix.mul_assoc J,Matrix.mul_assoc J,
      columnMatrix_isometry,J_sq]
  calc
    _ = adj (columnMatrix g) * (columnMatrix g * columnMatrix g⁻¹) := by
      rw [← columnMatrix_mul,mul_inv_cancel,columnMatrix_one,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,e,one_mul]

def fromPlane (g : G₀) (h : Integral (rowMatrix g)) : Linear :=
  ⟨⟨columnMatrix g,columnMatrix g⁻¹,
    by rw [← columnMatrix_mul,mul_inv_cancel,columnMatrix_one],
    by rw [← columnMatrix_mul,inv_mul_cancel,columnMatrix_one]⟩,
    (asRows_integral _).mp (by rw [columnMatrix_rows]; exact h),columnMatrix_inv g⟩

theorem toPlane_fromPlane (g : G₀) (h : Integral (rowMatrix g)) :
    toPlane (fromPlane g h) = g := by
  apply rowMatrix_injective
  rw [toPlane_rows]
  exact columnMatrix_rows g

theorem toPlane_range (g : G₀) : g ∈ toPlane.range ↔ Integral (rowMatrix g) := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [toPlane_rows,asRows_integral]
    exact a.property.1
  intro h
  exact ⟨fromPlane g h,toPlane_fromPlane g h⟩

end
end ACSP.Hurwitz.Arithmetic

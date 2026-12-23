import ACSP.DihedralMoveMatrix

/-! # Integrality before and after changing the frame -/
namespace ACSP.Arithmetic.LocalIsometry
open Hermitian Hermitian.QuaternionModel Module Topology Matrix
open scoped Matrix
noncomputable section
variable {K D I : Type} [Field K] [Ring D] [StarRing D] [Algebra K D]
    [Fintype I] [DecidableEq I] (B : QuaternionModel K D) (d : I → Kˣ)
local notation "V" => (I → D)
local notation "H" => B.hermitian d
local notation "G" => LocalIsometry B d
local notation "e" => Pi.basisFun D I

variable (R : Subring D) (C : (Matrix I I D)ˣ)

omit [StarRing D] [DecidableEq I] in
theorem integral_product {X Y : Matrix I I D} (a : ∀ i j, X i j ∈ R)
    (b : ∀ i j, Y i j ∈ R) (i j : I) : (X * Y) i j ∈ R := by
  rw [Matrix.mul_apply]
  exact R.sum_mem fun k _ => R.mul_mem (a i k) (b k j)

theorem moved_integral (st : ∀ x ∈ R, star x ∈ R)
    (a : ∀ i j, C.val i j ∈ R) (b : ∀ i j, C.inv i j ∈ R) (g : G) :
    (∀ i j, moved B d C g i j ∈ R) ↔ ∀ i j, rows g i j ∈ R := by
  constructor
  · intro h i j
    have h' := integral_product R (integral_product R b h) a j i
    rw [moved_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,C.inv_val,one_mul,
      Matrix.mul_assoc,C.inv_val,mul_one,column_entry] at h'
    simpa only [star_star] using st _ h'
  intro h
  have z (i j : I) : columns B d g i j ∈ R := st _ (h j i)
  exact integral_product R (integral_product R a z) b

end
end ACSP.Arithmetic.LocalIsometry

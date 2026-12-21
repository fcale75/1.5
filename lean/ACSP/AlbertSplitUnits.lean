import ACSP.AlbertFiveEquivalence

/-! # The split norm one torus in the quaternion subalgebra -/
namespace ACSP.Cayley.Double.Corner.Local
open Matrix Entries Module Hermitian Coordinates QuaternionAlgebra
open scoped Matrix Quaternion
noncomputable section
variable {K : Type} [Field K] [CharZero K] {a b : K}
local notation "Quat" => ℍ[K,a,b]

def splitUnit (a b : K) (t : Kˣ) : ℍ[K,a,b] :=
  ⟨(t.val + t.inv)/2, (t.val - t.inv)/2, 0, 0⟩

theorem splitUnit_one : splitUnit a b 1 = 1 := by
  ext <;> simp [splitUnit]

theorem splitUnit_mul (ha : a = 1) (s t : Kˣ) :
    splitUnit a b (s*t) = splitUnit a b s * splitUnit a b t := by
  subst a
  ext <;> simp [splitUnit] <;> ring

theorem splitUnit_norm (ha : a = 1) (t : Kˣ) :
    star (splitUnit a b t) * splitUnit a b t = 1 := by
  have h : star (splitUnit a b t) = splitUnit a b t⁻¹ := by
    ext <;> simp [splitUnit] <;> ring
  rw [h,← splitUnit_mul ha,inv_mul_cancel,splitUnit_one]

theorem splitUnit_coord (t : Kˣ) :
    (splitUnit a b t).re + (splitUnit a b t).imI = t.val := by
  simp [splitUnit]
  ring

def splitPair (ha : a = 1) (b : K) (t : Kˣ × Kˣ) : unitPair ℍ[K,a,b] :=
  (⟨_,splitUnit_norm ha t.1⟩,⟨_,splitUnit_norm ha t.2⟩)


def splitDiagonal (B : QuaternionModel K Quat) (d : Kˣ) (ha : a = 1) : Kˣ × Kˣ →* isometries (gram (D := Quat) (d : K)) where
  toFun t := unitDiagonal B d (splitPair ha b t)
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    rw [unitDiagonal_val]
    change diagonal ![splitUnit a b 1,splitUnit a b 1,1] = (1 : Mat Quat)
    rw [splitUnit_one]
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  map_mul' s t := by
    apply Subtype.ext
    apply Units.ext
    rw [Subgroup.coe_mul,Units.val_mul]
    rw [unitDiagonal_val,unitDiagonal_val,unitDiagonal_val,diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp [splitPair,splitUnit_mul ha]

end
end ACSP.Cayley.Double.Corner.Local

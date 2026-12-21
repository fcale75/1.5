import ACSP.AlbertOperator

/-! # The quaternionic group as a unitary subgroup of the local matrix space -/
namespace ACSP.Cayley.Double
open Matrix Topology LocalPower Hermitian
open scoped Matrix.Norms.Elementwise Matrix
noncomputable section

variable {K D : Type} [NontriviallyNormedField K] [Ring D] [StarRing D] [Algebra K D]
    (B : QuaternionModel K D) (d : Kˣ)
local notation "H" => gram (D := D) (d : K)

def columns : isometries H →* Mat D where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' _ _ := rfl

def adjoint : Mat D →ₗ[K] Mat D where
  toFun x := gram (D := D) (d : K)⁻¹ * xᴴ * H
  map_add' x y := by rw [conjTranspose_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' a x := by
    have e : (a • x)ᴴ = a • xᴴ := by
      ext i j
      rw [conjTranspose_apply,Matrix.smul_apply,star_scale B,Matrix.smul_apply,conjTranspose_apply]
    rw [e,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

theorem adjoint_full (y : Mat D) (h : y * adjoint B d y = 1) (k : adjoint B d y * y = 1) :
    y ∈ Set.range (columns (D := D) d) := by
  have inv : H * gram (D := D) (d : K)⁻¹ = 1 := by
    simpa only [Units.val_inv_eq_inv_val,inv_inv] using gram_inverse (D := D) d⁻¹
  have eq := congrArg (fun z => H * z) k
  change H * (gram (D := D) (d : K)⁻¹ * yᴴ * H * y) = H * 1 at eq
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,inv,
    Matrix.one_mul,Matrix.mul_one] at eq
  exact ⟨⟨⟨y,_,h,k⟩,eq⟩,rfl⟩

variable {O : Type} [NormedEntries O] [NormedSpace K O] [StarRing O] (C : Coordinates K D O)

namespace Coordinates

def embedMatrix : Mat D →ₗ[K] Mat O where
  toFun x := C.join x 0
  map_add' x y := by
    ext i j
    change C.incl (x i j + y i j) = C.incl (x i j) + C.incl (y i j)
    rw [map_add]
  map_smul' a x := by
    ext i j
    change C.incl (a • x i j) = a • C.incl (x i j)
    rw [map_smul]

theorem embed_one : C.embedMatrix 1 = 1 := by
  ext i j
  change C.incl ((1 : Mat D) i j) = (1 : Mat O) i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h,C.incl_one]

theorem embed_mul (x y : Mat D) :
    C.embedMatrix (x * y) = C.embedMatrix x * C.embedMatrix y := by
  ext i j
  change C.incl ((x*y) i j) = (C.embedMatrix x * C.embedMatrix y) i j
  rw [Matrix.mul_apply,Matrix.mul_apply,map_sum]
  exact Finset.sum_congr rfl fun k _ => (C.incl_mul (x i k) (y k j)).symm

variable [CompleteSpace K] [IsScalarTower K O O] [SMulCommClass K O O] [FiniteDimensional K O]

def unitary : (matrixProduct K O).Unitary (Mat D) (isometries H) where
  ι := C.embedMatrix
  injective := Function.LeftInverse.injective (g := C.first) (fun x => C.first_join x 0)
  one := C.embed_one
  mul := C.embed_mul
  rep := columns d
  faithful := fun _ _ e => Subtype.ext (Units.ext e)
  J := adjoint B d
  adj := inverse_formula d
  full := adjoint_full B d

theorem unitary_image (a : isometries H) :
    (C.unitary B d).image a = C.join a.val.val 0 := rfl

end Coordinates
end
end ACSP.Cayley.Double

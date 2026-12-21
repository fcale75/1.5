import ACSP.QuaternionChange

/-!
# Quaternionic Hermitian forms with prescribed diagonal

Keep the entries of the diagonal in the ground field. They may have
different signs at the different real places.
-/
namespace ACSP.Hermitian.QuaternionModel
open Matrix Module
open scoped Matrix
noncomputable section

variable {I F D : Type*} [Fintype I] [Field F] [Ring D] [StarRing D] [Algebra F D]
    (B : QuaternionModel F D) (d : I → Fˣ)

include B in
theorem star_scalar (x : F) : star (algebraMap F D x) = algebraMap F D x := by
  apply B.equiv.injective
  rw [B.conj,B.equiv.commutes]
  exact QuaternionAlgebra.star_coe x

def hermitian (B : QuaternionModel F D) : Form D (I → D) where
  h x y := ∑ i, x i * algebraMap F D (d i).val * star (y i)
  add x y z := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  mul a x y := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  symm x y := by simp only [star_sum,star_mul,star_star,B.star_scalar,mul_assoc]

variable [DecidableEq I]

def gramMatrix (d : I → Fˣ) : GL I F where
  val := diagonal (fun i => (d i).val)
  inv := diagonal (fun i => (d i).inv)
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

theorem gram_eq (i j : I) :
    (B.hermitian d).h (Pi.basisFun D I i) (Pi.basisFun D I j) =
      algebraMap F D ((gramMatrix d).val i j) := by
  simp only [hermitian,Pi.basisFun_apply,Pi.single_apply,gramMatrix,diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [h]
  · intro k _ ne
    rw [ite_eq_right ne,zero_mul,zero_mul]
  · simp

variable {P : Type*} [Field P] (σ : F →+* P)

def localDiagonal : I → Pˣ := fun i => Units.map σ.toMonoidHom (d i)

omit [DecidableEq I] in
theorem local_scalar (c : F) :
    B.toLocal σ (algebraMap F D c) = algebraMap P (B.Local σ) (σ c) := by
  change B.mapCoefficients σ (B.equiv (algebraMap F D c)) = _
  rw [B.equiv.commutes]
  change B.mapCoefficients σ (↑c) = ↑(σ c)
  ext <;> simp [mapCoefficients]

omit [DecidableEq I] in
theorem local_form (x y : I → D) :
    ((B.localModel σ).hermitian (localDiagonal d σ)).h (B.toLocal σ ∘ x) (B.toLocal σ ∘ y) =
      B.toLocal σ ((B.hermitian d).h x y) := by
  simp only [hermitian,map_sum,map_mul,local_star,local_scalar]
  rfl

end
end ACSP.Hermitian.QuaternionModel

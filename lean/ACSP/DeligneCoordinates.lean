import ACSP.PELClassComparison

/-! # Coordinates on the Deligne torus over any real algebra -/
namespace ACSP.Picard.Sim.PEL
noncomputable section
open scoped TensorProduct
variable (S : Type) [CommRing S] [Algebra ℝ S]
local notation "Q" => QuadraticAlgebra S (-1) 0
local notation "Z" => S ⊗[ℝ] ℂ

def complexPoint : ℂ →ₐ[ℝ] (Q) where
  toFun z := ⟨algebraMap ℝ S z.re, algebraMap ℝ S z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply ℝ S (Q)]
    ext <;> simp

def torusCoordinates : (Z) →ₐ[S] (Q) :=
  AlgHom.liftEquiv ℝ S ℂ (Q) (complexPoint S)

theorem torusCoordinates_tmul (s : S) (z : ℂ) :
    torusCoordinates S (s ⊗ₜ[ℝ] z) =
      ⟨s * algebraMap ℝ S z.re,s * algebraMap ℝ S z.im⟩ :=
  AlgHom.liftEquiv_tmul (complexPoint S) _ _

def torusTensor (z : Q) : Z := z.re ⊗ₜ[ℝ] (1:ℂ) + z.im ⊗ₜ[ℝ] Complex.I

theorem torusTensor_coordinates (x : Z) : torusTensor S (torusCoordinates S x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    simp only [torusTensor,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
      TensorProduct.add_tmul] at *
    rw [add_add_add_comm,hx,hy]
  | tmul s z =>
    rw [torusCoordinates_tmul,torusTensor]
    change (s * algebraMap ℝ S z.re) ⊗ₜ[ℝ] (1:ℂ) +
      (s * algebraMap ℝ S z.im) ⊗ₜ[ℝ] Complex.I = _
    rw [mul_comm s,mul_comm s,← Algebra.smul_def,← Algebra.smul_def,
      TensorProduct.smul_tmul,TensorProduct.smul_tmul,← TensorProduct.tmul_add,
      Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]

theorem coordinates_torusTensor (z : Q) : torusCoordinates S (torusTensor S z) = z := by
  rw [torusTensor,map_add,torusCoordinates_tmul,torusCoordinates_tmul]
  ext <;> simp

theorem torusCoordinates_bijective : Function.Bijective (torusCoordinates S) :=
  ⟨Function.LeftInverse.injective (torusTensor_coordinates S),
    Function.RightInverse.surjective (coordinates_torusTensor S)⟩

end
end ACSP.Picard.Sim.PEL


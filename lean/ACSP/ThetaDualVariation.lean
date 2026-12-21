import ACSP.ThetaTangent
import Mathlib.Algebra.DualNumber

/-! # A first order point tested against an arbitrary second point

For a function e on K × K, variation in the first argument gives
ε times the contraction with the tangent vector. The second argument
is allowed to take values in any algebra over the dual numbers. -/
namespace ACSP.Inversion.Cartier
open TensorProduct TrivSqZeroExt
open Algebra.TensorProduct (productMap productMap_apply_tmul)
open scoped DualNumber
noncomputable section
variable {k R A : Type} [Field k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] (p : R →ₐ[k] k) (f : R →ₗ[k] k)
    (h : ∀ x y, f (x*y) = p x * f y + p y * f x)

include h in
theorem derivative_one : f 1 = 0 := by
  have e := h 1 1
  rw [one_mul,map_one p,one_mul] at e
  exact add_left_cancel ((add_zero (f 1)).trans e).symm

def variation (h : ∀ x y, f (x*y) = p x * f y + p y * f x) : R →ₐ[k] DualNumber k where
  toFun x := inl (p x) + inr (f x)
  map_zero' := by simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by simp [derivative_one p f h]
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> simp [h,mul_comm]
  commutes' b := by
    have z : f (algebraMap k R b) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,derivative_one p f h,smul_zero]
    rw [z,p.commutes]
    simp [algebraMap_eq_inl]

theorem variation_eq (x : R) :
    variation p f h x = algebraMap k (DualNumber k) (p x) +
      ε * algebraMap k (DualNumber k) (f x) := by
  change inl (p x) + inr (f x) = inl (p x) + ε * inl (f x)
  congr 1
  apply TrivSqZeroExt.ext <;> simp

theorem variation_trivial
    (eq : variation p f h = (Algebra.ofId k (DualNumber k)).comp p) : f = 0 := by
  ext x
  have e := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun eq x)
  change (inl (p x) + inr (f x) : DualNumber k).snd = (inl (p x) : DualNumber k).snd at e
  simpa using e

theorem variation_product (i : DualNumber k →ₐ[k] A) (g : R →ₐ[k] A) (z : R ⊗[k] R) :
    productMap (i.comp (variation p f h)) g z =
      productMap ((Algebra.ofId k A).comp p) g z + i ε * g (contract f z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,AlgHom.comp_apply,
      variation_eq,map_add,map_mul,i.commutes,i.commutes,contract_tmul,map_smul,
      Algebra.smul_def,add_mul,mul_assoc]
    rfl
  | add z w hz hw =>
    rw [map_add,map_add,map_add,map_add,mul_add,hz,hw,add_add_add_comm]

end
end ACSP.Inversion.Cartier

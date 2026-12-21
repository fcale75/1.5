import ACSP.ThetaSquareZero

/-! # Doubling squares the ideal of agreement of two kernel points -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing D] [Algebra k D]
namespace FiniteKernel
variable {Y : Type} [AddCommGroup Y] (p : (R →ₐ[k] D) ↪ Y)
    (Δ : R →ₐ[k] (R ⊗[k] R))
    (add : ∀ f g, p ((productMap f g).comp Δ) = p f + p g)


omit [CharP k 2] in
theorem tensor_square (f g : R →ₐ[k] D) {I : Ideal D}
    (same : ∀ x, f x - g x ∈ I) (z : R ⊗[k] R) :
    (productMap f f z + productMap g g z) - (productMap f g z + productMap g f z) ∈ I^2 := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [productMap_apply_tmul,productMap_apply_tmul,productMap_apply_tmul,productMap_apply_tmul,
      show f x * f y + g x * g y - (f x * g y + g x * f y) =
        (f x - g x) * (f y - g y) by ring,pow_two]
    exact Ideal.mul_mem_mul (same x) (same y)
  | add x y hx hy =>
    simp only [map_add]
    convert (I^2).add_mem hx hy using 1
    abel

def twice (f : R →ₐ[k] D) : R →ₐ[k] D := (productMap f f).comp Δ

include add in
theorem closer (f g : R →ₐ[k] D) {I : Ideal D} (same : ∀ x, f x - g x ∈ I) (x : R) :
    twice Δ f x - twice Δ g x ∈ I^2 := by
  have two (z : D) : z + z = 0 := by
    rw [← two_mul,← map_ofNat (algebraMap k D),CharTwo.two_eq_zero,map_zero,zero_mul]
  have swap : (productMap f g).comp Δ = (productMap g f).comp Δ :=
    p.injective (by rw [add,add,add_comm])
  have e : productMap f g (Δ x) = productMap g f (Δ x) := DFunLike.congr_fun swap x
  have h := tensor_square f g same (Δ x)
  rw [e,two,sub_zero] at h
  rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left (two _)]
  exact h

include add in
theorem power (f g : R →ₐ[k] D) {I : Ideal D} (same : ∀ x, f x - g x ∈ I)
    (c : ℕ) (nil : I^(2^c) = ⊥) : (2^c : ℕ) • p f = (2^c : ℕ) • p g := by
  induction c generalizing f g I with
  | zero =>
    rw [pow_zero,pow_one] at nil
    have eq : f = g := AlgHom.ext fun x =>
      sub_eq_zero.mp (Ideal.mem_bot.mp (nil ▸ same x))
    rw [eq]
  | succ n ih =>
    rw [pow_succ',pow_mul] at nil
    have h := ih _ _ (closer p Δ add f g same) nil
    unfold twice at h
    rw [add,add,← two_smul ℕ,← two_smul ℕ,← mul_smul,← mul_smul,← pow_succ] at h
    exact h

end FiniteKernel
end
end ACSP.Inversion

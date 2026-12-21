import ACSP.ThetaFiberBound

/-! # Doubling two points with the same reduction modulo a square-zero ideal -/
namespace ACSP.Inversion
open Module TensorProduct Algebra.TensorProduct
noncomputable section
variable {k R S D : Type} [Field k] [CharP k 2] [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] [CommRing D] [Algebra k D]


omit [CharP k 2] in
theorem tensor_difference (f g : S →ₐ[k] D) {I : Ideal D} (sq : I^2 = ⊥)
    (same : ∀ x, f x - g x ∈ I) (z : S ⊗[k] S) :
    productMap f f z + productMap g g z = productMap f g z + productMap g f z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    have e := Ideal.mul_mem_mul (same x) (same y)
    rw [← pow_two,sq,Ideal.mem_bot] at e
    change f x * f y + g x * g y = f x * g y + g x * f y
    linear_combination e
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy, add_add_add_comm]

theorem double_equal {Y : Type} [AddCommGroup Y] (p : (S →ₐ[k] D) ↪ Y)
    (Δ : S →ₐ[k] (S ⊗[k] S))
    (add : ∀ f g, p ((productMap f g).comp Δ) = p f + p g)
    (f g : S →ₐ[k] D) {I : Ideal D} (sq : I^2 = ⊥) (same : ∀ x, f x - g x ∈ I) :
    2 • p f = 2 • p g := by
  have two (z : D) : z + z = 0 := by
    rw [← two_mul,← map_ofNat (algebraMap k D),CharTwo.two_eq_zero,map_zero,zero_mul]
  have swap : (productMap f g).comp Δ = (productMap g f).comp Δ :=
    p.injective (by rw [add,add,add_comm])
  rw [two_smul,two_smul,← add,← add]
  apply congrArg p
  ext x
  have h := tensor_difference f g sq same (Δ x)
  have e : productMap f g (Δ x) = productMap g f (Δ x) := DFunLike.congr_fun swap x
  rw [e,two] at h
  exact add_right_cancel (h.trans (two _).symm)

end
end ACSP.Inversion

import ACSP.HurwitzFourierAdjoint

/-!
# Both duality conventions in the finite Weil model

Choose c so that ψ(c² a) = χ(−a). The pairing is the sum of
u(cx)v(x). At three take c = 1 with opposite characters. At
five take c = 2 with the same character.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

variable (c : F) (nc : c ≠ 0) (ψ χ : F → kˣ)
    (opp : ∀ a, ψ (c^2*a) = χ (-a))

def rescale (c : F) : Module.End k (Functions F k) where
  toFun u x := u (c • x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype F] in
theorem rescale_apply (u : Functions F k) (x : Space F) :
    rescale c u x = u (c • x) := rfl

include nc in
omit [Fintype F] in
theorem cancel_scale (u : Functions F k) :
    rescale c⁻¹ (rescale c u) = u := by
  funext x
  rw [rescale_apply,rescale_apply,smul_inv_smul₀ nc]

omit [Fintype F] in
theorem rescale_norm (u : Functions F k) :
    rescale c (symmetrize F k u) = symmetrize F k (rescale c u) := by
  funext x
  change u (c • x) + u (-(c • x)) = u (c • x) + u (c • -x)
  rw [smul_neg]

include nc opp in
theorem rescale_fourier (i : Fin 3) (u : Functions F k) :
    rescale c (partialFourier ψ i u) =
      partialFourier (fun a => χ (-a)) i (rescale c u) := by
  funext x
  rw [rescale_apply]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ c nc)
  intro t
  have e : c • Function.update x i t = Function.update (c • x) i (c*t) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change (χ (-(-(x i*t))) : k) • rescale c u (Function.update x i t) =
    (ψ (-((c*x i)*(c*t))) : k) • u (Function.update (c • x) i (c*t))
  rw [rescale_apply,e,show -((c*x i)*(c*t)) = c^2 * (-(x i*t)) by ring,opp]

include nc opp in
theorem paired_fourier [CharP k 2] (add : ∀ a b, χ (a+b) = χ a * χ b)
    (nt : ∃ t, χ t ≠ 1) (odd : Odd (Fintype.card F)) (i : Fin 3) (u v : Functions F k) :
    (∑ x, rescale c (partialFourier ψ i u) x * partialFourier χ i v x) =
      ∑ x, rescale c u x * v x := by
  rw [rescale_fourier c nc ψ χ opp,opposite_dot χ add nt odd]

include opp in
theorem paired_shear (add : ∀ a b, χ (a+b) = χ a * χ b)
    (q : Space F → F) (hom : ∀ x, q (c • x) = c^2 * q x) (u v : Functions F k) :
    (∑ x, rescale c (fun y => (ψ (q y) : k) * u y) x * ((χ (q x) : k) * v x)) =
      ∑ x, rescale c u x * v x := by
  have z : χ 0 = 1 := mul_left_cancel (a := χ 0) (by rw [← add,zero_add,mul_one])
  apply Finset.sum_congr rfl
  intro x _
  rw [rescale_apply,rescale_apply,hom,opp,mul_mul_mul_comm,← Units.val_mul,← add,
    neg_add_cancel,z,Units.val_one,one_mul]

end
end ACSP.Hurwitz.FiniteModel

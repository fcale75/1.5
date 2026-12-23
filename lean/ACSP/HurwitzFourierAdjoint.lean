import ACSP.HurwitzLevelEqualities

/-!
# Transposing a coordinate Fourier operator

In the sum over x and the Fourier variable, exchange the latter
with the i-th coordinate of x. The two Fourier matrices for
opposite additive characters are inverses.
-/
namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

def switch (i : Fin 3) : Equiv.Perm (Space F × F) :=
  Equiv.ofBijective (fun p => (Function.update p.1 i p.2,p.1 i))
    (Function.Involutive.bijective (by
      rintro ⟨x,t⟩
      simp [Function.update_idem]))

theorem adjoint (ψ : F → kˣ) (i : Fin 3) (u v : Functions F k) :
    (∑ x, partialFourier ψ i u x * v x) =
      ∑ x, u x * partialFourier ψ i v x := by
  simp only [partialFourier,Residue.fourier,Finset.sum_mul,Finset.mul_sum,smul_eq_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (switch i)
  rintro ⟨x,t⟩
  simp only [switch,Equiv.ofBijective_apply,Function.update_self,
    Function.update_idem,Function.update_eq_self,mul_comm t (x i)]
  ac_rfl

variable (χ : F → kˣ) (add : ∀ a b, χ (a+b) = χ a * χ b) (nt : ∃ t, χ t ≠ 1)
    (odd : Odd (Fintype.card F))

include add nt odd in
theorem inverse [CharP k 2] (i : Fin 3) (v : Functions F k) :
    partialFourier (fun a => χ (-a)) i (partialFourier χ i v) = v := by
  funext x
  have e := partial_square χ add nt odd i v (Function.update x i (-x i))
  simp only [Function.update_self,neg_neg,Function.update_idem,Function.update_eq_self] at e
  refine Eq.trans ?_ e
  simp only [partialFourier,Residue.fourier,Function.update_idem,Function.update_self,
    neg_neg,neg_mul]

include add nt odd in
theorem opposite_dot [CharP k 2] (i : Fin 3) (u v : Functions F k) :
    (∑ x, partialFourier (fun a => χ (-a)) i u x * partialFourier χ i v x) =
      ∑ x, u x * v x := by
  rw [adjoint,inverse χ add nt odd]

end
end ACSP.Hurwitz.FiniteModel

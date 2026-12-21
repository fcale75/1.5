import ACSP.WeilDeligneComparison

/-! # Changing the basis of the finite inertia representation

The monodromy matrix is conjugated along with the inertial type.
This permits a separate basis at each auxiliary prime. -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {k Γ : Type} [Field k] [Group Γ] {e : k ≃+* ℂ}
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
local notation "G" => GL (Fin 2) ℂ

variable {ρ : Γ →* GL (Fin 2) k} {τ : Γ →* G} {N : M}

theorem InertiaFormula.conjugate (h : InertiaFormula e ρ τ N) (u : G) :
    InertiaFormula e ρ ((MulAut.conj u).toMonoidHom.comp τ) (u.val * N * (u⁻¹).val) := by
  obtain ⟨sq,comm,c,t,j⟩ := h
  let f := fun A : M => u.val * A * (u⁻¹).val
  have cancel (A : M) : (u⁻¹).val * (u.val * A) = A := by
    rw [← Matrix.mul_assoc,Units.inv_mul,one_mul]
  have mul (A B : M) : f A * f B = f (A * B) := by
    simp only [f,Matrix.mul_assoc,cancel]
  have add (a : ℂ) : f (1 + a • N) = 1 + a • f N := by
    simp only [f,mul_add,mul_one,add_mul,Units.mul_inv,Matrix.mul_smul,Matrix.smul_mul]
  change f N ^ 2 = 0 ∧ (∀ g, Commute (f (τ g).val) (f N)) ∧ _
  refine ⟨?_,?_,c*u⁻¹,t,fun g => ?_⟩
  · rw [pow_two,mul,← pow_two,sq]
    simp [f]
  · intro g
    exact show f (τ g).val * f N = f N * f (τ g).val by
      rw [mul,mul,(comm g).eq]
  change _ = (c*u⁻¹).val * (f (τ g).val * (1 + t g • f N)) * ((c*u⁻¹)⁻¹).val
  rw [j,← add,mul,_root_.mul_inv_rev,inv_inv,Units.val_mul,Units.val_mul]
  simp only [f,Matrix.mul_assoc,cancel]

end
end ACSP.LocalInertia

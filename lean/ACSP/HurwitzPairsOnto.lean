import ACSP.HurwitzFourierOperator

/-! # Lifting the generators to normalized intertwiners -/

namespace ACSP.Hurwitz.FiniteModel.Construction
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F

local notation "Ops" => Functions F k ≃ₗ[k] Functions F k
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b) (nt : ∃ a, ψ a ≠ 1)
variable [CharP k 2] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

include two
theorem fourier_normal (i : Fin 3) : Normalized (fourierOp ψ add nt odd i) := by
  refine ⟨fourier_reflect ψ i,?_⟩
  intro f even
  rw [fourier_value,partial_zero ψ add]
  have h (t : F) : f (Function.update 0 i (-t)) = f (Function.update 0 i t) := by
    have eq := congrFun even (Function.update 0 i t)
    simpa only [reflect,← Function.update_neg,neg_zero] using eq
  rw [even_sum two (fun t => f (Function.update 0 i t)) h]
  simp

theorem fourier_cov (i : Fin 3) :
    Covariant ψ (exchange F i) (fourierOp ψ add nt odd i) := by
  intro w f
  obtain ⟨u,v,rfl⟩ := Sp.split w
  rw [fourier_value,fourier_value,exchange_pair]
  funext x
  rw [shifted,partialFourier,partialFourier,Residue.fourier,Residue.fourier,
    Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.subRight (v i))
  intro t
  simp only [Equiv.subRight_apply,smul_eq_mul,shifted,← mul_assoc,
    ← Units.val_mul,← add]
  rw [phase_exchange two,update_subtract]

include add nt odd in
theorem first_onto : Function.Surjective (first ψ) := by
  apply MonoidHom.range_eq_top.mp
  apply generate
  · intro B h
    exact ⟨⟨(upper B h,shearOp ψ B),shear_cov ψ add two B h,shear_normal ψ add B⟩,rfl⟩
  intro i
  exact ⟨⟨(exchange F i,fourierOp ψ add nt odd i),fourier_cov ψ add nt odd two i,
    fourier_normal ψ add nt odd two i⟩,rfl⟩

end
end ACSP.Hurwitz.FiniteModel.Construction

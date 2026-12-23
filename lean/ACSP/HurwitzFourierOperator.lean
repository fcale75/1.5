import ACSP.HurwitzShearOperator

/-! # The coordinate Fourier transform and its inverse -/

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

include add nt odd in
theorem fourth_power (i : Fin 3) (f : Functions F k) :
    partialFourier ψ i (partialFourier ψ i (partialFourier ψ i (partialFourier ψ i f))) = f := by
  funext x
  rw [partial_square ψ add nt odd,partial_square ψ add nt odd]
  simp

def fourierOp (i : Fin 3) : Ops where
  toFun := partialFourier ψ i
  invFun f := partialFourier ψ i (partialFourier ψ i (partialFourier ψ i f))
  left_inv f := fourth_power ψ add nt odd i f
  right_inv f := fourth_power ψ add nt odd i f
  map_add' f g := by
    funext x
    simp [partialFourier,Residue.fourier,mul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [partialFourier,Residue.fourier,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem fourier_value (i : Fin 3) (f : Functions F k) :
    fourierOp ψ add nt odd i f = partialFourier ψ i f := rfl

omit [CharP k 2] in
theorem fourier_reflect (i : Fin 3) (f : Functions F k) :
    reflect (partialFourier ψ i f) = partialFourier ψ i (reflect f) := by
  funext x
  apply Fintype.sum_equiv (Equiv.neg F)
  intro t
  change (ψ (-((-x) i * t)) : k) • f (Function.update (-x) i t) =
    (ψ (-(x i * (-t))) : k) • f (-Function.update x i (-t))
  rw [← Function.update_neg,neg_neg,Pi.neg_apply,neg_mul,mul_neg]

include two in
theorem even_sum (a : F → k) (h : ∀ t, a (-t) = a t) : ∑ t, a t = a 0 := by
  classical
  rw [← Finset.add_sum_erase _ a (Finset.mem_univ 0)]
  suffices ∑ t ∈ Finset.univ.erase 0, a t = 0 by rw [this,add_zero]
  apply Finset.sum_involution (fun t _ => -t)
  · intro t _
    rw [h,CharTwo.add_self_eq_zero]
  · intro t ht _ eq
    have z : 2*t = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp eq
    exact (Finset.mem_erase.mp ht).1 ((mul_eq_zero.mp z).resolve_left two)
  · intro t _
    exact neg_neg t
  intro t ht
  exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ht).1,Finset.mem_univ _⟩

end
end ACSP.Hurwitz.FiniteModel.Construction

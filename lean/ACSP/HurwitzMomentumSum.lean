import ACSP.HurwitzFiniteCovariance

/-! # Summation over momenta extracts the value at the origin

Multiply the translation through a by the character of -b·a/2.
Summing over all momenta b gives the mass at a times f(0).
-/

namespace ACSP.Hurwitz.FiniteModel
open Module FixedLine
noncomputable section
variable {F k : Type} [Field F] [Fintype F] [Field k]

open Sp Matrix
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F


local notation "W₃" => Vec (Fin 3) F
variable (D : Formulas F k)
variable [CharP k 2] [DecidableEq F] (odd : Odd (Fintype.card F)) (two : (2 : F) ≠ 0)

include odd in
theorem momentum_orthogonal (x : Space F) :
    (∑ b : Space F, (D.ψ (b ⬝ᵥ x) : k)) = if x = 0 then 1 else 0 := by
  split
  · rename_i hx
    have h : Odd (Fintype.card (Space F)) := by
      rw [Fintype.card_fun]
      exact odd.pow
    obtain ⟨m,hm⟩ := h
    rw [hx]
    simp only [dotProduct_zero,D.at_zero,Units.val_one,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,hm,Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,
      zero_mul,zero_add,Nat.cast_one]
  rename_i hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  obtain ⟨y,hy⟩ := D.nt
  let z : Space F := Pi.single i (y/x i)
  have hz : z ⬝ᵥ x = y := by unfold z; rw [single_dotProduct,div_mul_cancel₀ _ hi]
  let s := ∑ b : Space F, (D.ψ (b ⬝ᵥ x) : k)
  have eq : (D.ψ y : k)*s = s := by
    unfold s
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft z)
    intro b
    rw [show (Equiv.addLeft z) b = z+b from rfl,add_dotProduct,hz,D.add,Units.val_mul]
  exact (mul_eq_zero.mp (show ((D.ψ y : k)-1)*s = 0 by
    rw [sub_mul,eq,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr fun h => hy (Units.ext h))

def massAt (a : Space F) : Functions F k := fun x => if x = a then 1 else 0

include odd two in
theorem sum_momenta (a : Space F) (f : Functions F k) (unit : f 0 = 1) :
    (∑ b : Space F, (D.ψ (-(b ⬝ᵥ a)/2) : k) • translateBy D (Sum.elim b a) f) =
      massAt a := by
  funext x
  have phase (b : Space F) : -(b ⬝ᵥ a)/2 + phaseAt b a x = b ⬝ᵥ (x-a) := by
    rw [phaseAt,dotProduct_sub]
    field_simp
    ring
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,translate_pair,← mul_assoc,
    ← Units.val_mul,← D.add,phase]
  rw [← Finset.sum_mul,momentum_orthogonal D odd,massAt]
  simp only [sub_eq_zero]
  split
  · rename_i h
    rw [h,sub_self,unit,one_mul]
  rw [zero_mul]

end
end ACSP.Hurwitz.FiniteModel

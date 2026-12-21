import ACSP.ResidueCharacter

/-!
# A nonzero character of the residue field

For a nonconstant vector-valued function on an odd finite field,
at least one Fourier coefficient with nonzero parameter survives.
The same formula applies when the values are linear maps.
-/
namespace ACSP.Residue
open scoped BigOperators
noncomputable section
variable {F k V : Type} [Field F] [Fintype F] [Field k] [AddCommGroup V] [Module k V]
    (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ y, ψ y ≠ 1)

def fourier (v : F → V) (a : F) : V := ∑ t, (ψ (-(a*t)) : k) • v t

include add nt in
theorem orthogonal [DecidableEq F] (x : F) :
    (∑ a, (ψ (a*x) : k)) = if x = 0 then (Fintype.card F : k) else 0 := by
  split
  · rename_i h
    have zero : ψ 0 = 1 := by
      apply mul_left_cancel (a := ψ 0)
      rw [← add,add_zero,mul_one]
    simp [h,zero]
  rename_i h
  obtain ⟨y,hy⟩ := nt
  let s := ∑ a, (ψ (a*x) : k)
  have e : (ψ y : k)*s = s := by
    unfold s
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.addLeft (y/x))
    intro a
    change (ψ y : k) * (ψ (a*x) : k) = (ψ ((y/x+a)*x) : k)
    rw [add_mul,div_mul_cancel₀ _ h,add,Units.val_mul]
  exact (mul_eq_zero.mp (show ((ψ y : k)-1)*s = 0 by rw [sub_mul,e,one_mul,sub_self])).resolve_left
    (sub_ne_zero.mpr fun bad => hy (Units.ext bad))

include add nt in
theorem inversion (v : F → V) (x : F) :
    (∑ a, (ψ (a*x) : k) • fourier ψ v a) = (Fintype.card F : k) • v x := by
  classical
  simp only [fourier,Finset.smul_sum,← mul_smul,← Units.val_mul,← add,← sub_eq_add_neg,
    ← mul_sub]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,orthogonal ψ add nt,sub_eq_zero]
  simp [ite_smul]

include add nt in
theorem nonzero (card : (Fintype.card F : k) ≠ 0) (v : F → V)
    {x y : F} (ne : v x ≠ v y) : ∃ a : F, a ≠ 0 ∧ fourier ψ v a ≠ 0 := by
  classical
  by_contra! h
  have e (t : F) : (Fintype.card F : k) • v t = (ψ 0 : k) • fourier ψ v 0 := by
    rw [← inversion ψ add nt,Finset.sum_eq_single 0]
    · rw [zero_mul]
    · intro a _ ha
      rw [h a ha,smul_zero]
    · simp
  exact ne (smul_right_injective V card ((e x).trans (e y).symm))

include add in
theorem shift (v : F → V) (a u : F) :
    fourier ψ (fun t => v (t+u)) a = (ψ (a*u) : k) • fourier ψ v a := by
  unfold fourier
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro t
  change (ψ (-(a*t)) : k) • v (t+u) =
    (ψ (a*u) : k) • (ψ (-(a*(t+u))) : k) • v (t+u)
  rw [← mul_smul,← Units.val_mul,← add,show a*u + -(a*(t+u)) = -(a*t) by ring]

end
end ACSP.Residue

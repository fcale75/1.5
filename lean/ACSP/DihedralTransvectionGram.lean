import ACSP.DihedralTransvectionBlock

/-! # The transvection preserves the integral form, including its two exchanged axes -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {R : Type} [CommRing R]
local notation "V₂" => (Fin 2 → R)
local notation "M₂" => Matrix (Fin 2) (Fin 2) R

variable {I : Type} [Fintype I] [DecidableEq I] (τ : Equiv.Perm I)
    (inv : Function.Involutive τ) (z : I → Fin 2 → R)

def transvection : Matrix I I (M₂) :=
  1 + Matrix.of fun i j => outer (z i) (z (τ j))

omit [Fintype I] in
theorem transvection_apply (i j : I) : transvection τ z i j =
    (if i = j then 1 else 0) + outer (z i) (z (τ j)) := by
  rw [transvection,Matrix.add_apply,Matrix.one_apply,Matrix.of_apply]

variable [IsDomain R] [CharZero R]

omit [DecidableEq I] in
include inv in
theorem sum_wedge : ∑ l, wedge (z l) (z (τ l)) = 0 := by
  let a := ∑ l, wedge (z l) (z (τ l))
  have eq : a = -a := by
    unfold a
    conv_lhs => rw [← Equiv.sum_comp τ (fun l => wedge (z l) (z (τ l)))]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inv i,wedge]
    ring
  apply (mul_eq_zero.mp (show 2 * a = 0 by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp eq)).resolve_left
  exact two_ne_zero

include inv in
theorem transvection_gram (i j : I) :
    ∑ l, (transvection τ z l i).adjugate * transvection τ z (τ l) j =
      if τ i = j then 1 else 0 := by
  have eq (l : I) : τ l = j ↔ l = τ j :=
    ⟨fun e => (inv l).symm.trans (congrArg τ e),fun e => by rw [e,inv]⟩
  have adj (l : I) : (transvection τ z l i).adjugate =
      (if l = i then 1 else 0) - outer (z (τ i)) (z l) := by
    rw [transvection_apply,adjugate_sum,outer_adjugate,sub_eq_add_neg]
    split <;> simp
  simp only [adj,sub_mul,Finset.sum_sub_distrib,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [transvection_apply]
  simp only [transvection_apply,mul_add,mul_ite,eq,mul_one,mul_zero,outer_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ← Finset.sum_smul,sum_wedge τ inv z,zero_smul,add_zero,add_sub_cancel_right]

end
end ACSP.Arithmetic.Dihedral.RankOne

import ACSP.RowAction

/-! # Additive relations in the split symplectic model -/
namespace ACSP.Sp
open Matrix
open scoped Matrix
noncomputable section
variable {P I : Type*} [Field P] [Fintype I] [DecidableEq I]
    (a b c d : GroupSp I P)

theorem matrix_sum_iff :
    a.val + b.val = c.val + d.val ↔ ∀ v, act a v + act b v = act c v + act d v := by
  unfold act
  constructor
  · intro h v
    rw [← add_mulVec, ← add_mulVec, h]
  intro h
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [add_mulVec, add_mulVec, h]

theorem inverse_sum (h : a.val + b.val = c.val + d.val) :
    (a⁻¹).val + (b⁻¹).val = (c⁻¹).val + (d⁻¹).val := by
  have adj (g : GroupSp I P) (u v : Vec I P) :
      form u (act g⁻¹ v) = form (act g u) v := by
    rw [← preserved g u (act g⁻¹ v), ← act_mul, mul_inv_cancel, act_one]
  apply (matrix_sum_iff _ _ _ _).mpr
  intro v
  funext i
  let u := J I P *ᵥ basis P i
  have sum (x y : Vec I P) : form u (x+y) = form u x + form u y := by
    unfold form
    rw [mulVec_add,dotProduct_add]
  have sum' (x y : Vec I P) : form (x+y) v = form x v + form y v := add_dotProduct _ _ _
  refine (partner i _).symm.trans (Eq.trans ?_ (partner i _))
  change form u _ = form u _
  rw [sum,sum,adj,adj,adj,adj,← sum',← sum',(matrix_sum_iff _ _ _ _).mp h]

end
end ACSP.Sp

namespace ACSP.Hermitian.RowModel
open Sp
noncomputable section
variable {P D V I : Type*} [Field P] [Ring D] [StarRing D] [AddCommGroup V]
    [Module D V] [Fintype I] [DecidableEq I] {H : Form D V} (R : RowModel H P I)

theorem action_sum (a b c d : GroupSp I P) :
    a.val + b.val = c.val + d.val ↔
      ∀ v, (R.action a).val v + (R.action b).val v =
        (R.action c).val v + (R.action d).val v := by
  rw [matrix_sum_iff]
  constructor
  · intro h v
    apply R.rows.injective
    funext i
    simp only [map_add,Pi.add_apply,action_rows,h]
  intro h v
  obtain ⟨x,hx⟩ := R.rows.surjective (fun _ => v)
  have e := congrArg (fun z => R.rows z 0) (h x)
  simpa only [map_add,Pi.add_apply,action_rows,hx] using e

end
end ACSP.Hermitian.RowModel

import ACSP.CyclicPair
import ACSP.SymmetricLifts
import Mathlib.Tactic.LinearCombination

/-! # A nondegenerate theta pairing on a plane

If two lifts commute, their images are dependent. Otherwise every
element would be a product of their powers and a scalar.
-/
namespace ACSP.Arithmetic.Dihedral.Cyclic
open Sp Inversion Multiplicative
open scoped commutatorElement
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "M" => Vec Unit (ZMod p)

theorem form_plane (x y : M) :
    form x y = x (.inr ()) * y (.inl ()) - x (.inl ()) * y (.inr ()) := by
  simp [form,Matrix.J,dotProduct,Fintype.sum_sum_type,Matrix.mulVec]
  ring

theorem span_pair {x y : M} (ne : form x y ≠ 0) (z : M) :
    ∃ a b : ZMod p, a • x + b • y = z := by
  refine ⟨form z y / form x y,form x z / form x y,?_⟩
  rw [form_plane] at ne
  ext (i|i) <;> cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,form_plane] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff ne] <;> ring

variable {k G : Type} [Field k] [Group G]
    {E : ThetaExtension k G (Multiplicative (Vec Unit (ZMod p)))}

theorem commute_zero
    (nd : ∀ x, (∀ t, Commute x t) → E.q x = 1)
    {x y : G} (c : Commute x y) : form (E.q x).toAdd (E.q y).toAdd = 0 := by
  by_contra ne
  have center (t : G) : Commute x t := by
    obtain ⟨a,b,e⟩ := span_pair ne (E.q t).toAdd
    have eq : E.q t = E.q (x ^ a.val * y ^ b.val) := by
      apply toAdd.injective
      rw [map_mul,map_pow,map_pow,toAdd_mul,toAdd_pow,toAdd_pow,
        ← Nat.cast_smul_eq_nsmul (ZMod p),← Nat.cast_smul_eq_nsmul (ZMod p) b.val,
        ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,e]
    obtain ⟨r,rfl⟩ := E.compare eq
    exact (E.central r x).symm.mul_right (((Commute.refl x).pow_right _).mul_right
      (c.pow_right _))
  apply ne
  rw [nd x center,toAdd_one,form_plane]
  simp

theorem detect
    (nd : ∀ x, (∀ t, Commute x t) → E.q x = 1)
    (x y z : G) (eq : ⁅x,y⁆ = ⁅x,z⁆) :
    form (E.q x).toAdd (E.q y).toAdd = form (E.q x).toAdd (E.q z).toAdd := by
  have c : Commute (z⁻¹ * y) x⁻¹ := by
    rw [commutatorElement_def,commutatorElement_def] at eq
    have h := congrArg (fun g => z⁻¹ * (x⁻¹ * g) * y) eq
    simp only [mul_assoc,inv_mul_cancel_left] at h
    change z⁻¹ * y * x⁻¹ = x⁻¹ * (z⁻¹ * y)
    simpa only [mul_assoc,inv_mul_cancel,mul_one] using h
  have h := commute_zero nd c.inv_right.symm
  simp only [inv_inv,map_mul,map_inv,toAdd_mul,toAdd_inv,form_plane] at h
  simp only [Pi.add_apply,Pi.neg_apply] at h
  rw [form_plane,form_plane,← sub_eq_zero]
  linear_combination h

end
end ACSP.Arithmetic.Dihedral.Cyclic

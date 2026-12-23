import ACSP.HurwitzCubicDeterminant

/-! # The determinant kernel on the presentation -/
namespace ACSP.Hurwitz.Arithmetic
open Quaternion
noncomputable section
open Words
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)

include root in
theorem root_not_one : z ≠ 1 := by
  intro h
  rw [h,one_pow,CharTwo.add_self_eq_zero,zero_add] at root
  exact one_ne_zero root

theorem determinant_kernel (w : H) :
    deltaTwo z root (wordMap w) = 1 ↔ cubic w = 1 := by
  change (deltaTwo z root).comp wordMap w = 1 ↔ _
  rw [determinant_cubic]
  change (z^2)^(cubic w).toAdd.val = 1 ↔ _
  constructor
  · intro e
    have lt := (cubic w).toAdd.val_lt
    have val : (cubic w).toAdd.val = 0 := by
      rcases (show (cubic w).toAdd.val = 0 ∨ (cubic w).toAdd.val = 1 ∨
          (cubic w).toAdd.val = 2 by omega) with he|he|he
      · exact he
      · rw [he,pow_one] at e
        exact (root_not_one _ (squared_root z root) e).elim
      rw [he] at e
      exact (root_not_one _ (squared_root _ (squared_root z root)) e).elim
    apply Multiplicative.toAdd.injective
    exact (ZMod.val_injective 3) val
  intro e
  rw [e]
  exact pow_zero _

def actualLevel {G : Type} [Group G] (red : Projective →* G) : Subgroup Projective :=
  (deltaTwo z root).ker ⊓ red.ker

theorem level_preimage {G : Type} [Group G] (red : Projective →* G) :
    (actualLevel z root red).comap wordMap = (cubic.prod (red.comp wordMap)).ker := by
  ext w
  change (deltaTwo z root (wordMap w) = 1 ∧ red (wordMap w) = 1) ↔
    (cubic w,red (wordMap w)) = ((1 : C₃),(1 : G))
  rw [determinant_kernel,Prod.mk.injEq]

end
end ACSP.Hurwitz.Arithmetic

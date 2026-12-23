import ACSP.HurwitzThreeObstruction

/-!
# The two nonzero points of an axis over the field of three elements

On S the two values coincide. Since the Fourier coefficients at
these two points sum to one, evaluation at the first point is fixed
by the partial Fourier transform.
-/
namespace ACSP.Hurwitz.FixedLine
open Module Inflation
noncomputable section
variable {k G : Type} [Field k] [Group G]
local notation "F" => ZMod 3
variable (ψ : F → kˣ) (add : ∀ a b, ψ (a+b) = ψ a * ψ b)
    (nt : ∃ t, ψ t ≠ 1)


theorem three_sum (h : F → k) : (∑ a, h a) = h 0 + (h 1 + h (-1)) := by
  rw [show (Finset.univ : Finset F) = {0,1,-1} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]

def axisPoint (i : Fin 3) : Space F := Function.update 0 i 1

def axisEval (i : Fin 3) : Dual k (S F k) :=
  (LinearMap.proj (axisPoint i)).comp (S F k).subtype

include add in
theorem axis_mass (i : Fin 3) :
    (partialFourier ψ i (delta F k) - delta F k) (axisPoint i) = 1 := by
  classical
  have z : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  have h (t : F) : Function.update (0 : Space F) i t = 0 ↔ t = 0 := by
    constructor
    · intro eq
      simpa using congrFun eq i
    · rintro rfl
      exact Function.update_eq_self _ _
  simp [partialFourier,Residue.fourier,delta,axisPoint,h,z]

include add nt in
theorem axis_invariant [CharP k 2] (i : Fin 3) (f : S F k) :
    partialFourier ψ i f.val (axisPoint i) = f.val (axisPoint i) := by
  have z : ψ 0 = 1 := mul_left_cancel (a := ψ 0) (by rw [← add,zero_add,mul_one])
  have h := Residue.orthogonal ψ add nt (-1)
  rw [three_sum] at h
  simp only [zero_mul,z,Units.val_one,one_mul,neg_mul,neg_neg,neg_eq_zero,one_ne_zero,
    ite_false] at h
  have sum : (ψ (-1) : k) + (ψ 1 : k) = 1 := by
    apply add_left_cancel (a := (1 : k))
    rw [h,CharTwo.add_self_eq_zero]
  have flip : Function.update (0 : Space F) i (-1) = -axisPoint i := by
    funext j
    by_cases e : j = i <;> simp [axisPoint,e]
  have zero : Function.update (0 : Space F) i 0 = 0 := Function.update_eq_self _ _
  unfold partialFourier Residue.fourier
  rw [three_sum]
  simp only [axisPoint,Function.update_self,Function.update_idem,zero,f.property.1,
    mul_zero,zero_add,one_mul,neg_neg,flip,← f.property.2 (Function.update 0 i 1),smul_eq_mul]
  change (ψ (-1) : k) * f.val (axisPoint i) + (ψ 1 : k) * f.val (axisPoint i) = _
  rw [← add_mul,sum,one_mul]
  rfl

end
end ACSP.Hurwitz.FixedLine

import ACSP.NormAxis

/-!
# Norm one at a split place

In matrix coordinates the quaternionic involution is the adjugate,
so the condition of norm one is precisely determinant one.
-/
namespace ACSP.SplitUnitary
open Matrix
open scoped Matrix
noncomputable section
variable {D P : Type*} [Ring D] [StarRing D] [Field P] (δ : D ≃+* Two P)
    (adj : ∀ a, δ (star a) = adjugate (δ a))

include adj in
theorem norm_one_iff (x : D) : x ∈ unitary D ↔ (δ x).det = 1 := by
  constructor
  · intro h
    have e := congrArg δ (Unitary.star_mul_self_of_mem h)
    rw [map_mul,adj,adjugate_mul,map_one] at e
    simpa using congrArg (fun M : Two P => M 0 0) e
  intro h
  rw [Unitary.mem_iff]
  constructor <;> apply δ.injective
  · rw [map_mul,adj,adjugate_mul,h,one_smul,map_one]
  · rw [map_mul,adj,mul_adjugate,h,one_smul,map_one]

def normOneEquiv (adj : ∀ a, δ (star a) = adjugate (δ a)) :
    unitary D ≃* SpecialLinearGroup (Fin 2) P where
  toFun u := ⟨δ u.val,(norm_one_iff δ adj _).mp u.property⟩
  invFun X := ⟨δ.symm X.val,(norm_one_iff δ adj _).mpr
    (by rw [δ.apply_symm_apply]; exact X.property)⟩
  left_inv u := Subtype.ext (δ.symm_apply_apply _)
  right_inv X := Subtype.ext (δ.apply_symm_apply _)
  map_mul' u v := Subtype.ext (map_mul δ u.val v.val)

theorem normOneEquiv_apply (u : unitary D) : (normOneEquiv δ adj u).val = δ u.val := rfl

end
end ACSP.SplitUnitary

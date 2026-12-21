import ACSP.JacobiParabolic
import ACSP.SchwartzSpace

/-!
# The two-variable Schrödinger representation

The translations and modulations have the same multiplication law
as the matrices in the stabilizer of the first vector of Sp₆.
-/
namespace ACSP.Sp.Jacobi
open Matrix Weil
open scoped Matrix
noncomputable section
variable {P k : Type*} [Field P] [TopologicalSpace P] [Field k]

abbrev S (k P : Type*) [Field k] [TopologicalSpace P] := Schwartz k (Fin 2 → P)

def coordinates (P : Type*) [Field P] [TopologicalSpace P] : Space P ≃ₜ (Fin 2 → P) where
  toFun := free
  invFun x := ⟨![1,x 0,x 1],rfl⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact u.property.symm
    · rfl
    · rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_apply 0
    · exact continuous_apply 1

omit [TopologicalSpace P] in
theorem free_shift (v : Four P) (u : Space P) : free (shift v u) = free u - right v := by
  funext i; fin_cases i <;> rfl

variable [IsTopologicalRing P] {ψ : P → kˣ} (lc : IsLocallyConstant ψ) (c : P)

def schrodinger (lc : IsLocallyConstant ψ) (c : P) (v : Four P) (t : P) : S k P ≃ₗ[k] S k P :=
  Schwartz.operator (Homeomorph.subRight (right v))
    (fun x => ψ (c * (t + 2 * (left v ⬝ᵥ x) - (left v ⬝ᵥ right v))))
    (lc.comp_continuous (continuous_const.mul ((continuous_const.add
      (continuous_const.mul (continuous_const.dotProduct continuous_id))).sub continuous_const)))

theorem schrodinger_apply (v : Four P) (t : P) (f : S k P) (x : Fin 2 → P) :
    (schrodinger lc c v t f).val x =
      (ψ (c * (t + 2 * (left v ⬝ᵥ x) - (left v ⬝ᵥ right v))) : k) * f.val (x - right v) :=
  rfl

theorem on_slice (v : Four P) (t : P) (f : S k P) (u : Space P) :
    (schrodinger lc c v t f).val (free u) = (ψ (phase c v t u) : k) * f.val (free (shift v u)) := by
  rw [free_shift]; rfl

theorem schrodinger_mul (add : ∀ x y, ψ (x+y) = ψ x * ψ y) (v w : Four P) (t r : P) :
    schrodinger lc c v t * schrodinger lc c w r =
      schrodinger lc c (v+w) (t+r+form w v) := by
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  funext x
  have h : c * (t + 2 * (left v ⬝ᵥ x) - (left v ⬝ᵥ right v)) +
      c * (r + 2 * (left w ⬝ᵥ (x - right v)) - (left w ⬝ᵥ right w)) =
      c * (t+r+form w v + 2 * (left (v+w) ⬝ᵥ x) - (left (v+w) ⬝ᵥ right (v+w))) := by
    rw [pair_formula]
    simp only [left,right,Function.comp_apply,Pi.add_apply,dotProduct,Pi.sub_apply,Fin.sum_univ_two]
    ring
  rw [LinearEquiv.mul_apply,schrodinger_apply,schrodinger_apply,schrodinger_apply,
    ← mul_assoc,← Units.val_mul,← add,h,sub_sub]
  rfl

end
end ACSP.Sp.Jacobi

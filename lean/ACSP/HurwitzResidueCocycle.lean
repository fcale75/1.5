import ACSP.HurwitzCubicPencil

/-! # All cubic cocycles factor through reduction at two -/
namespace ACSP.Hurwitz.Arithmetic.ResiduePencil
open Words Matrix
noncomputable section
variable {K : Type} [Field K] [CharP K 2] (z : K) (root : z^2+z+1 = 0)
local notation "Vec" => Fin 3 → K
set_option maxHeartbeats 2000000

open Presentation groupCohomology

def translation := value (z^2) (squared_root z root)

theorem law_translation (g h : H) :
    translation z root (g*h) = character z root g * translation z root h + translation z root g := by
  unfold translation
  rw [cocycle]
  have e : (z^2)^2 = z := by rw [← pow_mul,show 2*2 = 3+1 by decide,pow_succ,
    cube_scalar z root,one_mul]
  have eq : weight (z^2) (squared_root z root) g = character z root g := by
    change ((z^2)^2) ^ (cubic g).toAdd.val = z ^ (cubic g).toAdd.val
    rw [e]
  rw [eq]

omit [CharP K 2] in
theorem char_gen (i : Gen) : character z root (PresentedGroup.of i) = z := by
  change z^(cubic (PresentedGroup.of i)).toAdd.val = z
  rw [cubic_generator,show unit.toAdd.val = 1 from rfl,pow_one]

theorem expansion (f : H → K)
    (law : ∀ g h, f (g*h) = character z root g * f h + f g) (x : H) :
    f x = (f B - f A) * translation z root x + (character z root x - 1) * (f A / (z - 1)) := by
  let F (g : H) := (f B - f A) * translation z root g +
    (character z root g - 1) * (f A / (z - 1))
  have hF (g h : H) : F (g*h) = character z root g * F h + F g := by
    unfold F
    rw [law_translation,map_mul]
    ring
  let c : cocycles₁ (twist z root) := ⟨f,(mem_cocycles₁_iff _).mpr law⟩
  let d : cocycles₁ (twist z root) := ⟨F,(mem_cocycles₁_iff _).mpr hF⟩
  have eq : c = d := by
    apply evaluate_injective
    funext i
    change f (PresentedGroup.of i) = F (PresentedGroup.of i)
    unfold F translation
    rw [first_column,char_gen,mul_div_cancel₀ _ (sub_ne_zero.mpr (root_not_one z root))]
    cases i <;> simp [A,B]
  exact congrFun (congrArg Subtype.val eq) x

theorem factors (f : H → K)
    (law : ∀ g h, f (g*h) = character z root g * f h + f g) {g h : H}
    (same : matrix (z^2) (squared_root z root) g = matrix (z^2) (squared_root z root) h)
    (det : cubic g = cubic h) : f g = f h := by
  have e : character z root g = character z root h := congrArg
    (fun s : C₃ => z^s.toAdd.val) det
  rw [expansion z root f law g,expansion z root f law h,e]
  unfold translation value
  rw [same]

end
end ACSP.Hurwitz.Arithmetic.ResiduePencil

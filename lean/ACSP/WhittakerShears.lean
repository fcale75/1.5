import ACSP.WhittakerIntertwiner

/-! # Double cosets with a maximal off-diagonal entry -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}
variable {ψ : P →+ Additive ℂˣ}
    (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1)

def reflected (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1) (g : G) : Prop :=
  ∃ u v : depth r small, reverseGL g = u.val * g * v.val ∧
    depthChar integral small u * depthChar integral small v = 1

theorem shear_reflection (g : G) {x y : G}
    (hx : x ∈ depth r small) (hy : y ∈ depth r small)
    (cancel : x.val 0 1 + y.val 0 1 = 0) (eq : reverseGL g = x*g*y) :
    reflected integral small g := by
  refine ⟨⟨x,hx⟩,⟨y,hy⟩,eq,?_⟩
  change (ψ (x.val 0 1 / r.val^2) + ψ (y.val 0 1 / r.val^2)).toMul = 1
  rw [← map_add,← add_div,cancel,zero_div,map_zero]
  rfl

theorem lower_reflect (g : G) (nz : g.val 0 1 ≠ 0)
    (le : ‖(g.val 0 0 - g.val 1 1) / g.val 0 1‖ ≤ ‖r.val‖) : reflected integral small g := by
  let t := (g.val 0 0 - g.val 1 1) / g.val 0 1
  have h (a : P) (ha : ‖a‖ ≤ ‖r.val‖) : lower a ∈ depth r small :=
    depth_entries.mpr ⟨by simp [lower],by simp [lower],ha,by simp [lower]⟩
  refine shear_reflection integral small g (h t le) (h (-t) (by rwa [norm_neg]))
    (by simp [lower]) ?_
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reverseGL,reflect,lower,t,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> (try field_simp) <;> ring

theorem upper_reflect (g : G) (nz : g.val 1 0 ≠ 0)
    (le : ‖(g.val 0 0 - g.val 1 1) / g.val 1 0‖ ≤ ‖r.val‖) : reflected integral small g := by
  let t := (g.val 0 0 - g.val 1 1) / g.val 1 0
  have h (a : P) (ha : ‖a‖ ≤ ‖r.val‖) : upper a ∈ depth r small :=
    depth_entries.mpr ⟨by simp [upper],ha,by simp [upper],by simp [upper]⟩
  refine shear_reflection integral small g (h (-t) (by rwa [norm_neg])) (h t le)
    (by simp [upper]) ?_
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reverseGL,reflect,upper,t,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> (try field_simp) <;> ring

end
end ACSP.ClassSet.Kirillov

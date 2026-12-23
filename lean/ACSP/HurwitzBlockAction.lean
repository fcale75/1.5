import ACSP.HurwitzBlockAxis

/-! # The restriction of the finite Weil action to any of the three factors -/
namespace ACSP.Hurwitz.FiniteModel.Blocks
open Matrix Sp
noncomputable section
variable {F k : Type} [Field F] [Field k]
local notation "L" => SpecialLinearGroup (Fin 2) F
local notation "J₃" => GroupSp (Fin 3) F
local notation "M₃" => Matrix (Fin 3) (Fin 3) F
local notation "M₆" => Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) F

open ProductCohomology Inflation
variable [Fintype F] (D : Formulas F k) (two : (2:F) ≠ 0)

include two

theorem shear_action (i : Fin 3) (t : F) (f : Functions F k) (x : Space F) :
    D.Ω (axis i (n t)) f x = (D.ψ (t*(x i)^2) : k) * f x := by
  rw [axis_n]
  refine (D.shear _ (transpose_single i i (2*t)) f x).trans ?_
  have e : quadratic (single i i (2*t)) x = t*(x i)^2 := by
    rw [two_mul,single_add,orbit_entry two,pow_two]
  rw [e]

theorem plane (i : Fin 3) : Plane (D.Ω.comp (axis i)) i := by
  apply plane_generators _ i D.ψ D.nt n (w F) (generate two)
  · exact shear_action D two i
  intro f
  rw [MonoidHom.comp_apply,axis_w,D.fourier]

theorem detects_line (i : Fin 3) (line : Set (Space F))
    (mem : ∀ t : F, Function.update (0 : Space F) i t ∈ line) :
    DetectsOrigin (D.Ω.comp (axis i)) line := by
  refine detects _ _ i mem D.ψ D.nt (fun t => ⟨n t,shear_action D two i t⟩) ⟨w F,?_⟩
  intro f
  rw [MonoidHom.comp_apply,axis_w,D.fourier]

end
end ACSP.Hurwitz.FiniteModel.Blocks

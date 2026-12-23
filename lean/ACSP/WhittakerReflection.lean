import ACSP.WhittakerDepth

/-! # Reflection of a matrix in its antidiagonal -/
namespace ACSP.ClassSet.Kirillov
open Matrix IsUltrametricDist Topology Filter Gelfand
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {P : Type} [NontriviallyNormedField P] [IsUltrametricDist P]
local notation "G" => GL (Fin 2) P
local notation "M" => Matrix (Fin 2) (Fin 2) P
variable {r : Pˣ}

section
omit [IsUltrametricDist P]
def reflect (a : M) : M := !![a 1 1,a 0 1;a 1 0,a 0 0]

theorem reflect_mul (a b : M) : reflect (a*b) = reflect b * reflect a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflect,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem reflect_one : reflect (1 : M) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflect]

omit [NontriviallyNormedField P] in
theorem reflect_twice (a : M) : reflect (reflect a) = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def reverseGL (g : G) : G where
  val := reflect g.val
  inv := reflect g.inv
  val_inv := by rw [← reflect_mul,g.inv_val,reflect_one]
  inv_val := by rw [← reflect_mul,g.val_inv,reflect_one]

theorem reverseGL_mul (g h : G) : reverseGL (g*h) = reverseGL h * reverseGL g :=
  Units.ext (reflect_mul _ _)

theorem reverseGL_continuous : Continuous (reverseGL (P := P)) := by
  apply Units.continuous_iff.mpr
  have ct : Continuous (reflect (P := P)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [reflect] <;> fun_prop
  exact ⟨ct.comp Units.continuous_val,ct.comp (Units.continuous_val.comp continuous_inv)⟩
end

def reverseDepth (small : ‖r.val‖ < 1) (g : depth r small) : depth r small :=
  ⟨reverseGL g.val,by
    obtain ⟨a,b,c,d⟩ := depth_entries.mp g.property
    exact depth_entries.mpr ⟨d,b,c,a⟩⟩

theorem reverseDepth_continuous (small : ‖r.val‖ < 1) : Continuous (reverseDepth small) :=
  (reverseGL_continuous.comp continuous_subtype_val).subtype_mk _

end
end ACSP.ClassSet.Kirillov

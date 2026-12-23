import ACSP.WhittakerDiagonal

/-! # The Gelfand trick for the congruence character -/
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

theorem depth_reflected (prim : ∀ a, (∀ t : P, ‖t‖ ≤ 1 → ψ (t*a) = 0) → ‖a‖ ≤ 1)
    (g : G) (support : ∀ u v : depth r small, u.val * g = g * v.val →
      depthChar integral small u = depthChar integral small v) :
    reflected integral small g := by
  obtain ⟨⟨i,j⟩,_,h⟩ := Finset.exists_max_image Finset.univ
    (fun z : Fin 2 × Fin 2 => ‖g.val z.1 z.2‖) Finset.univ_nonempty
  have big (a b) : ‖g.val a b‖ ≤ ‖g.val i j‖ := h (a,b) (Finset.mem_univ _)
  have nz : g.val i j ≠ 0 := by
    intro e
    apply g.ne_zero
    ext a b
    have hb := big a b
    rw [e,norm_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  have le := depth_diagonal integral small prim g support _ nz big
  fin_cases i <;> fin_cases j
  · exact diagonal_reflect integral small g nz
      (equal_diagonal_norm small nz (le_max_left _ _) le) le
  · exact lower_reflect integral small g nz le
  · exact upper_reflect integral small g nz le
  · have eq : ‖g.val 0 0‖ = ‖g.val 1 1‖ :=
      equal_diagonal_norm small nz (le_max_right _ _) le
    apply diagonal_reflect integral small g (norm_pos_iff.mp (by rw [eq]; exact norm_pos_iff.mpr nz)) eq
    rw [norm_div,eq,← norm_div]
    exact le

def depthReversal (integral : ∀ a, ‖a‖ ≤ 1 → ψ a = 0) (small : ‖r.val‖ < 1)
    (prim : ∀ a, (∀ t : P, ‖t‖ ≤ 1 → ψ (t*a) = 0) → ‖a‖ ≤ 1) :
    Reversal (depth r small).subtype (depthChar integral small) where
  flip := reverseGL
  rev := reverseGL_mul
  j := reverseDepth small
  ct := reverseDepth_continuous small
  inv := fun u => Subtype.ext (Units.ext (reflect_twice u.val.val))
  anti := fun a b => Subtype.ext (reverseGL_mul a.val b.val)
  rest := fun _ => rfl
  fix := fun _ => rfl
  test := depth_reflected integral small prim

end
end ACSP.ClassSet.Kirillov

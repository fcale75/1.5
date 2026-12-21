import ACSP.OrthogonalSquares

/-! # Fixing a subspace by pairs of reflections of equal length

If the complement represents every nonzero length, the second reflection
can be chosen to act trivially on the whole prescribed subspace.
-/
namespace ACSP.Cayley.Orthogonal
open Module
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F)


variable (sym : ∀ x y, B x y = B y x) (an : ∀ x : V, x ≠ 0 → B x x ≠ 0)
    (W : Submodule F V)
    (rep : ∀ v, B v v ≠ 0 → ∃ w, B w w = B v v ∧ ∀ y ∈ W, B w y = 0)

include sym an rep in
theorem fix_subspace [FiniteDimensional F V] (P : Module.End F V → Prop)
    (base : ∀ g, W ≤ fixed g → P g)
    (step : ∀ g v w, B v v ≠ 0 → B w w = B v v →
      P ((reflect B w).comp ((reflect B v).comp g)) → P g)
    (g : Module.End F V) (iso : ∀ x y, B (g x) (g y) = B x y) : P g := by
  by_cases full : W ≤ fixed g
  · exact base g full
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp full
  have moved : g x ≠ x := fun e => nx (mem_fixed.mpr e)
  let v := g x - x
  have nv := an v (sub_ne_zero.mpr moved)
  obtain ⟨w,eq,perp⟩ := rep v nv
  have nw := ne_of_eq_of_ne eq nv
  let h := (reflect B w).comp ((reflect B v).comp g)
  have grow : W ⊓ fixed g < W ⊓ fixed h := by
    have keep (y : V) (hy : y ∈ W) (fy : reflect B v (g y) = y) : y ∈ fixed h := by
      rw [mem_fixed]
      change reflect B w (reflect B v (g y)) = y
      rw [fy,reflect_apply,perp y hy,mul_zero,zero_smul,sub_zero]
    constructor
    · intro y hy
      exact ⟨hy.1,keep y hy.1 (mem_fixed.mp ((increase B sym an g iso moved).le hy.2))⟩
    intro le
    apply nx
    suffices fx : x ∈ fixed h from (le (show x ∈ W ⊓ fixed h from ⟨hx,fx⟩)).2
    apply keep x hx
    have e : 2 / B (g x - x) (g x - x) * B (g x - x) (g x) = 1 := by
      rw [div_mul_eq_mul_div,div_eq_one_iff_eq nv]
      unfold v
      simp only [map_sub,LinearMap.sub_apply,iso,sym x (g x)]
      ring
    unfold v
    rw [reflect_apply,e,one_smul,sub_sub_cancel]
  apply step g v w nv eq
  exact fix_subspace P base step h (fun y z =>
    (reflect_form B sym nw _ _).trans ((reflect_form B sym nv _ _).trans (iso y z)))
termination_by finrank F V - finrank F (W ⊓ fixed g : Submodule F V)
decreasing_by
  have lt := Submodule.finrank_lt_finrank_of_lt grow
  have le := (W ⊓ fixed h : Submodule F V).finrank_le
  change finrank F V - finrank F (W ⊓ fixed h : Submodule F V) <
    finrank F V - finrank F (W ⊓ fixed g : Submodule F V)
  omega

end
end ACSP.Cayley.Orthogonal

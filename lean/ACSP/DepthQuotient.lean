import ACSP.DepthDimension
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The quotient of the support lattice by the lattice of periods -/
namespace ACSP.Sp.Parameter.Depth
open Matrix Weil
open scoped Matrix
noncomputable section
variable {I P : Type} [Fintype I] [DecidableEq I] [NontriviallyNormedField P]
    {O : Subring P} {c s : Pˣ} {t : P}
variable (q : Ideal O)
    (test : ∀ z : O, c.val*s.val^2*z.val ∈ O ↔ z ∈ q)

include test in
omit [Fintype I] [DecidableEq I] in
theorem residue_reps (I : Type) : Nonempty (Reps I O c s (I → O ⧸ q)) := by
  choose r hr using (Ideal.Quotient.mk_surjective (I := q))
  let pt (y : I → O ⧸ q) (j : I) := s.val * (r (y j)).val
  have one (z : O) (y : O ⧸ q) :
      c.val*s.val*(s.val*z.val - s.val*(r y).val) ∈ O ↔ Ideal.Quotient.mk q z = y := by
    rw [show c.val*s.val*(s.val*z.val - s.val*(r y).val) =
      c.val*s.val^2*(z-r y).val by change _ = c.val*s.val^2*(z.val-(r y).val); ring,
      test,← Ideal.Quotient.eq,hr]
  refine ⟨⟨pt,?_,?_,?_,?_,?_⟩⟩
  · intro y j
    change s.val * (r (y j)).val / s.val ∈ O
    rw [mul_div_cancel_left₀ _ s.ne_zero]
    exact (r _).property
  · intro x hx
    let z : I → O := fun j => ⟨x j / s.val,hx j⟩
    refine ⟨fun j => Ideal.Quotient.mk q (z j),fun j => ?_⟩
    have h := (one (z j) _).mpr rfl
    rwa [show s.val*(z j).val = x j by exact mul_div_cancel₀ _ s.ne_zero] at h
  · intro y z small
    funext j
    exact (hr _).symm.trans ((one (r (y j)) (z j)).mp (small j))
  · intro j
    change c.val*s.val*(s.val*(r 0).val) ∈ O
    rw [show c.val*s.val*(s.val*(r 0).val) = c.val*s.val^2*(r 0).val by ring,test]
    exact (Ideal.Quotient.eq_zero_iff_mem).mp (hr _)
  intro y j
  have h := (one (-r (y j)) (-(y j))).mpr (by rw [map_neg,hr])
  change c.val*s.val*(-(s.val*(r (y j)).val) - s.val*(r (-(y j))).val) ∈ O
  rwa [show s.val*(-r (y j)).val = -(s.val*(r (y j)).val) from mul_neg _ _] at h

end
end ACSP.Sp.Parameter.Depth

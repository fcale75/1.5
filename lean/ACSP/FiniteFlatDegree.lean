import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # The degree of a finite flat cover over a connected base

For such a cover the rank is independent of the point. For the application
to maps between abelian varieties of equal dimension we extend by zero.
-/
namespace ACSP.FiniteDegree
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
open scoped Classical
set_option maxHeartbeats 2300000
variable {X Y Z T : Scheme.{0}}

def degree (f : X ⟶ Y) : ℕ :=
  if h : IsFinite f ∧ Flat f ∧ Surjective f ∧ Nonempty Y then
    f.finrank (Classical.choice h.2.2.2)
  else 0

theorem of_nonzero {f : X ⟶ Y} (h : degree f ≠ 0) :
    IsFinite f ∧ Flat f ∧ Surjective f ∧ Nonempty Y := by
  by_contra e
  exact h (dite_eq_right e)

theorem degree_eq (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f]
    [IsLocallyNoetherian Y] [PreconnectedSpace Y] (y : Y) : degree f = f.finrank y := by
  unfold degree
  rw [dite_eq_left (show IsFinite f ∧ Flat f ∧ Surjective f ∧ Nonempty Y from
    ⟨inferInstance,inferInstance,inferInstance,⟨y⟩⟩)]
  exact f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

theorem degree_pos (f : X ⟶ Y) [IsFinite f] [Flat f] [Surjective f] [Nonempty Y] :
    0 < degree f := by
  have h : IsFinite f ∧ Flat f ∧ Surjective f ∧ Nonempty Y :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  rw [degree,dite_eq_left h]
  exact (f.one_le_finrank_iff_surjective.mpr h.2.2.1) _

theorem degree_iso (f : X ⟶ Y) [IsIso f] [Nonempty Y] : degree f = 1 := by
  have h : IsFinite f ∧ Flat f ∧ Surjective f ∧ Nonempty Y :=
    ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  rw [degree,dite_eq_left h,Scheme.Hom.finrank_eq_one_of_isIso]
  rfl

theorem rank_pullback {p : T ⟶ X} {q : T ⟶ Z} {f : X ⟶ Y} {g : Z ⟶ Y}
    [IsFinite f] [Flat f] [Surjective f] [IsLocallyNoetherian Y] [PreconnectedSpace Y]
    (h : IsPullback p q f g) (z : Z) : degree f = q.finrank z := by
  rw [Scheme.Hom.finrank_of_isPullback p q f g h,degree_eq f (g z)]

end
end ACSP.FiniteDegree

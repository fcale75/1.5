import Mathlib.Tactic.LinearCombination
import ACSP.ComponentCocycle

/-!
# Detecting exactness downstairs

If the descended cocycle is exact, subtracting the pullback of its
primitive from the potential gives a function constant on each path
component. The function on components is the required primitive.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section

variable {Γ E Y X k : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [Field k]

namespace Components
variable [MulAction Γ X] (D : Components Γ E Y X) (c : actionCycles Γ X k)

theorem class_zero : D.classOf k c = 0 ↔ exactAction c := by
  change (Submodule.Quotient.mk (p := (boundary Y k).range) (D.descend k c) = 0) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f,hf⟩
    let w (e : E) := D.potential k c e - f (D.p e)
    have const (e e' : E) (eq : D.label e = D.label e') : w e = w e' := by
      obtain ⟨v⟩ := (D.component _ _).mp eq
      have h := D.path_value c v.toContinuousMap
      rw [← hf] at h
      change f (D.p (v 1)) - f (D.p (v 0)) =
        D.potential k c (v 1) - D.potential k c (v 0) at h
      rw [v.source,v.target] at h
      unfold w
      linear_combination h
    let r := Function.surjInv D.onto
    refine ⟨fun x => w (r x),fun g x => ?_⟩
    have ex (x : X) : D.label (r x) = x := Function.surjInv_eq _ _
    have same := const (r (g • x)) (g • r x) (by rw [ex,D.act,ex])
    dsimp only
    rw [same]
    unfold w
    rw [D.potential_change,D.quotient.map_smul,ex]
    abel
  rintro ⟨u,hu⟩
  refine ⟨fun y => -u (D.label (D.sectionOf y)),Subtype.ext ?_⟩
  have formula (e : E) :
      D.potential k c e = u (D.label e) - u (D.label (D.sectionOf (D.p e))) := by
    change c.val (D.move e) _ = _
    rw [hu,← D.act,show D.move e • D.sectionOf (D.p e) = e from (D.translate _).choose_spec]
  funext p
  change -u (D.label (D.sectionOf (p 1))) - -u (D.label (D.sectionOf (p 0))) =
    D.value k (D.potential k c) p
  rw [(D.stable c).compute p (D.lift p) (D.lift_eq p),formula,formula,
    D.same (D.lift p),show D.p (D.lift p 1) = p 1 from congrFun (D.lift_eq p) 1,
    show D.p (D.lift p 0) = p 0 from congrFun (D.lift_eq p) 0]
  abel

end Components
end
end ACSP.Picard.Singular

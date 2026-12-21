import ACSP.ComponentInjection

/-! # Degree-one descent on a disjoint union of connected spaces

The group permutes the components. A locally constant translation for
each group element is a function of the component label alone.
Changing the trivialization adds a coboundary.
-/
namespace ACSP.Picard.Singular
noncomputable section
variable {Γ X Y k : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [Field k]

def changeFrame (Γ X k : Type) [Group Γ] [MulAction Γ X] [Field k] :
    (X → k) →ₗ[k] actionCycles Γ X k where
  toFun f := ⟨fun g x => f (g • x) - f x,by
    intro g h x
    simp only [mul_smul]
    abel⟩
  map_add' f u := by
    apply Subtype.ext
    funext g x
    exact add_sub_add_comm _ _ _ _
  map_smul' r f := by
    apply Subtype.ext
    funext g x
    exact (smul_sub r _ _).symm

abbrev DescentClasses (Γ X k : Type) [Group Γ] [MulAction Γ X] [Field k] :=
  (actionCycles Γ X k) ⧸ (changeFrame Γ X k).range

namespace DescentClasses

def cls (Γ X k : Type) [Group Γ] [MulAction Γ X] [Field k] :
    actionCycles Γ X k →ₗ[k] DescentClasses Γ X k :=
  (changeFrame Γ X k).range.mkQ

theorem onto : Function.Surjective (cls Γ X k) := (changeFrame Γ X k).range.mkQ_surjective

theorem zero (c : actionCycles Γ X k) : cls Γ X k c = 0 ↔ exactAction c := by
  rw [cls,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f,fun _ _ => rfl⟩
  rintro ⟨f,h⟩
  exact ⟨f,Subtype.ext (funext fun g => funext fun x => (h g x).symm)⟩

variable (f : X → Y) (act : ∀ (g : Γ) x, f (g • x) = g • f x)

def restrict (k : Type) [Field k] (act : ∀ (g : Γ) x, f (g • x) = g • f x) :
    actionCycles Γ Y k →ₗ[k] actionCycles Γ X k where
  toFun c := ⟨fun g x => c.val g (f x),fun g h x => by simp only [act]; exact c.property _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (k : Type) [Field k] (act : ∀ (g : Γ) x, f (g • x) = g • f x) :
    DescentClasses Γ Y k →ₗ[k] DescentClasses Γ X k :=
  (changeFrame Γ Y k).range.liftQ ((cls Γ X k).comp (restrict f k act)) (by
    rintro _ ⟨b,rfl⟩
    apply (zero _).mpr
    refine ⟨b ∘ f,fun g x => ?_⟩
    change b (g • f x) - b (f x) = b (f (g • x)) - b (f x)
    rw [act])

theorem pull_cls (c : actionCycles Γ Y k) :
    pull f k act (cls Γ Y k c) = cls Γ X k (restrict f k act c) := rfl

end DescentClasses
end
end ACSP.Picard.Singular

import ACSP.CoverPaths

/-!
# The cocycle of the action on the path components of a covering space

Let Γ act freely on a disjoint union of path-connected spaces over X.
Starting with c(γ,x), choose a potential w on the cover with
w(γe) - w(e) = c(γ,x) for e in component x. The difference of w at
the ends of any lifted path gives a singular cocycle downstairs.
-/
namespace ACSP.Picard.Singular
open scoped unitInterval
noncomputable section

variable {Γ E Y X k : Type} [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [Field k]

variable [MulAction Γ X]

def actionCycles (Γ X k : Type) [Group Γ] [MulAction Γ X] [Field k] :
    Submodule k (Γ → X → k) where
  carrier := {c | ∀ g h x, c (g*h) x = c g (h • x) + c h x}
  zero_mem' := fun _ _ _ => (zero_add _).symm
  add_mem' := by
    intro u v hu hv g h x
    change u _ _ + v _ _ = u _ _ + v _ _ + (u _ _ + v _ _)
    rw [hu,hv,add_add_add_comm]
  smul_mem' := by
    intro r u hu g h x
    change r • u _ _ = r • u _ _ + r • u _ _
    rw [hu,smul_add]

def exactAction (c : actionCycles Γ X k) : Prop :=
  ∃ f : X → k, ∀ g x, c.val g x = f (g • x) - f x

structure Components (Γ E Y X : Type) [Group Γ] [TopologicalSpace E] [TopologicalSpace Y]
    [MulAction Γ E] [MulAction Γ X] extends Cover Γ E Y where
  label : E → X
  onto : Function.Surjective label
  act : ∀ (g : Γ) e, label (g • e) = g • label e
  component : ∀ e e', label e = label e' ↔ Joined e e'

namespace Components
variable (D : Components Γ E Y X)

def move (e : E) : Γ := (D.translate e).choose

theorem move_act (g : Γ) (e : E) : D.move (g • e) = g * D.move e := by
  let _ := D.quotient.isCancelSMul
  apply IsCancelSMul.right_cancel' _ _ (D.sectionOf (D.p e))
  have h : D.move (g • e) • D.sectionOf (D.p (g • e)) = g • e :=
    (D.translate _).choose_spec
  rw [D.quotient.map_smul] at h
  rw [h,mul_smul,show D.move e • D.sectionOf (D.p e) = e from (D.translate _).choose_spec]

def potential (k : Type) [Field k] : actionCycles Γ X k →ₗ[k] (E → k) where
  toFun c e := c.val (D.move e) (D.label (D.sectionOf (D.p e)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (c : actionCycles Γ X k)

theorem potential_change (g : Γ) (e : E) :
    D.potential k c (g • e) = c.val g (D.label e) + D.potential k c e := by
  change c.val (D.move _) (D.label (D.sectionOf (D.p (g • e)))) = _
  rw [D.quotient.map_smul,D.move_act,c.property,← D.act,
    show D.move e • D.sectionOf (D.p e) = e from (D.translate e).choose_spec]
  rfl

theorem same (v : C(I,E)) : D.label (v 0) = D.label (v 1) :=
  (D.component _ _).mpr ⟨⟨v,rfl,rfl⟩⟩

theorem stable : D.toCover.Stable (D.potential k c) := by
  intro g v
  rw [D.potential_change,D.potential_change,D.same v,add_sub_add_left_eq_sub]

def descend (k : Type) [Field k] : actionCycles Γ X k →ₗ[k] cocycles Y k :=
  ((D.value k).comp (D.potential k)).codRestrict _ (fun c => (D.stable c).cocycle)

theorem path_value (v : C(I,E)) :
    (D.descend k c).val ⟨D.p ∘ v,D.quotient.toIsQuotientMap.continuous.comp v.continuous⟩ =
      D.potential k c (v 1) - D.potential k c (v 0) :=
  (D.stable c).compute _ v rfl

def classOf (k : Type) [Field k] : actionCycles Γ X k →ₗ[k] H1 Y k :=
  (boundary Y k).range.mkQ.comp (D.descend k)

end Components
end
end ACSP.Picard.Singular

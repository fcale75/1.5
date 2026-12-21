import ACSP.InvariantSign

/-!
# The exactness input at the invariant characters

Use the transgression onto the metaplectic kernel. Two characters in
the same fiber differ by the restriction of a continuous character of
the arithmetic completion. Such a character vanishes on the perfect
dense subgroup of rational points.
-/
namespace ACSP.Kernel
open Topology
attribute [local instance] conjugation
noncomputable section

variable {Γ E G : Type*} [Group Γ] [Group E] [Group G] [TopologicalSpace E]
    {p : E →* G}

structure Transgression (p : E →* G) (M : Type*) where
  δ : circleCharacters E p.ker → M
  onto : Function.Surjective δ
  fiber : ∀ f g, δ f = δ g →
    ∃ h : E →* Multiplicative Circle, Continuous h ∧
      ∀ c : p.ker, f.val c - g.val c = (h c.val).toAdd

variable [Group.IsPerfect Γ] (j : Γ →* E) (dense : DenseRange j)

include j dense in
theorem perfect_completion (h : E →* Multiplicative Circle) (ct : Continuous h) (x : E) :
    h x = 1 := by
  have c : Continuous (fun y => (h y).toAdd) := ct
  apply Multiplicative.toAdd.injective
  refine dense.induction_on x (isClosed_eq c continuous_const) ?_
  intro g
  exact congrArg Multiplicative.toAdd (show h (j g) = 1 from
    Abelianization.commutator_subset_ker (h.comp j) Group.IsPerfect.mem_commutator)

variable {M : Type*} (δ : Transgression p M)

include j dense in
theorem Transgression.injective : Function.Injective δ.δ := by
  intro f g e
  obtain ⟨h,c,hg⟩ := δ.fiber f g e
  apply Subtype.ext
  funext x
  apply sub_eq_zero.mp
  rw [hg,perfect_completion j dense h c]
  rfl

include j dense δ in
theorem Transgression.count (size : Nat.card M = 2) :
    (circleCharacters E p.ker).ncard = 2 := by
  rw [← Nat.card_coe_set_eq,← size]
  exact Nat.card_congr (Equiv.ofBijective δ.δ ⟨δ.injective j dense,δ.onto⟩)

include j dense δ in
theorem Transgression.sign (size : Nat.card M = 2) :
    ∃ κ : p.ker →* Multiplicative (ZMod 2), Continuous κ ∧ Function.Surjective κ ∧
      (∀ (g : E) x, κ (g • x) = κ x) ∧ Metaplectic E κ :=
  invariant_sign (δ.count j dense size)

end
end ACSP.Kernel

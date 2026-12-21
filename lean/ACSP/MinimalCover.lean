import ACSP.WeilComparison

/-!
# The property of the cover needed on a slice

For coefficients of odd characteristic the nonsplit double cover
has no proper closed subgroup surjecting onto the base. In
characteristic two the identity map has this property as well,
and the element acting by minus one can be the identity.
-/
namespace ACSP.Cover
variable {E H : Type*} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
    {p : E →* H} {σ : E}

structure Minimal (p : E →* H) (σ : E) : Prop where
  continuous : Continuous p
  onto : Function.Surjective p
  sign : p σ = 1
  full : ∀ [IsTopologicalGroup E], ∀ J : Subgroup E, IsClosed (J : Set E) → (∀ h, ∃ u ∈ J, p u = h) → J = ⊤

theorem DoubleCover.minimal (c : DoubleCover p σ) : Minimal p σ :=
  ⟨c.continuous,c.onto,(c.ker _).mpr (Or.inr rfl),fun [_] => closed_surjective c⟩

theorem identity (H : Type*) [Group H] [TopologicalSpace H] : Minimal (MonoidHom.id H) 1 := by
  refine ⟨continuous_id,Function.surjective_id,rfl,?_⟩
  intro _ J _ sur
  apply top_unique
  intro h _
  obtain ⟨u,hu,e⟩ := sur h
  exact (show u = h from e) ▸ hu

end ACSP.Cover

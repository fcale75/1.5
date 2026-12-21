import ACSP.LiftedComponents
import ACSP.LocalIsotypic
import ACSP.TwistedDepth

/-! # Twisted invariants on a tensor factor give a condition on the entire representation. -/
namespace ACSP.ClassSet
open Filter Topology Weil Detection Picard Module
open scoped TensorProduct MonoidAlgebra
noncomputable section
variable {A G K X E : Type} [Group A] [Group G] [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E]
    (v : Factor G A) (π : A →* X ≃ₗ[K] X) (τ : G →* E ≃ₗ[K] E)

variable [TopologicalSpace A] {Z : Type} [CommGroup Z] (ν : G →* Z) (S : Set G)

theorem lift_twisted (i : X →ₗ[K] (A → K)) (inj : Function.Injective i)
    (eq : ∀ g y, i (π g y) = regular A K g (i y)) (lc : ∀ y, IsLocallyConstant (i y))
    (irr : ∀ W, Stable τ W → W ≠ ⊥ → W = ⊤) (cover : copies v π τ = ⊤)
    (depth : ∃ x : E, x ≠ 0 ∧ ∃ χ : Z →* Kˣ, ∀ g ∈ S, (χ (ν g)).val • τ g x = x)
    (y : X) : i y ∈ twistedDepth v.incl ν S K := by
  suffices sub : copies v π τ ≤ (twistedDepth v.incl ν S K).comap i from
    sub (show y ∈ copies v π τ by rw [cover]; trivial)
  apply Submodule.span_le.mpr
  rintro _ ⟨l,il,eqL,t,rfl⟩
  let b := i.comp l
  have eb (g : G) (x : E) : b (τ g x) = action K v.incl g (b x) := by
    rw [LinearMap.comp_apply,eqL,eq]; rfl
  have st : Stable (action K v.incl) b.range := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,eb g x⟩
  have simple : ∀ W ≤ b.range, Stable (action K v.incl) W → W ≠ ⊥ → W = b.range := by
    intro W sub stable ne
    have stable' : Stable τ (W.comap b) := by
      intro g x hx
      change b (τ g x) ∈ W
      rw [eb]
      exact stable g _ hx
    have non : W.comap b ≠ ⊥ := by
      obtain ⟨z,hz,nz⟩ := (Submodule.ne_bot_iff _).mp ne
      obtain ⟨u,rfl⟩ := sub hz
      exact (Submodule.ne_bot_iff _).mpr ⟨u,hz,fun h => nz (by rw [h,map_zero])⟩
    apply le_antisymm sub
    rintro _ ⟨u,rfl⟩
    exact show u ∈ W.comap b by rw [irr _ stable' non]; trivial
  obtain ⟨x,nx,χ,hχ⟩ := depth
  change b t ∈ twistedDepth v.incl ν S K
  refine Submodule.subset_span ⟨b.range,⟨t,rfl⟩,st,simple,b x,⟨x,rfl⟩,
    fun h => nx ((inj.comp il) (h.trans (map_zero b).symm)),lc _,χ,?_⟩
  intro g hg
  rw [← eb,← map_smul,hχ g hg]

end
end ACSP.ClassSet

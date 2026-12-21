import ACSP.RealizedCharacter

/-! # The complex constituent of the definite automorphic forms -/
namespace ACSP.ClassSet
open Weil Picard
noncomputable section
variable {A K X : Type} [Group A] [TopologicalSpace A] 
    [Field K]  [AddCommGroup X] [Module K X]
    {Γ : Subgroup A} {π : A →* X ≃ₗ[K] X} {e : K ≃+* ℂ}

structure ComplexConstituent (Γ : Subgroup A) (W : Submodule ℂ (A → ℂ)) : Prop where
  left : ∀ f ∈ W, ∀ γ ∈ Γ, ∀ a, f (γ*a) = f a
  smooth : ∀ f ∈ W, IsLocallyConstant (fun g => regular A ℂ g f)
  stable : Stable (regular A ℂ) W
  simple : ∀ U ≤ W, Stable (regular A ℂ) U → U ≠ ⊥ → U = W
  infinite : ¬ FiniteDimensional ℂ W

namespace Realization
variable (J : Realization Γ π e)

local instance : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
def space : Submodule ℂ (A → ℂ) := J.forms.range

theorem translate (x : X) (g : A) :
    J.forms (π g x) = regular A ℂ g (J.forms x) := funext (J.right g x)

theorem constituent (inf : ¬ FiniteDimensional K X)
    (ir : ∀ V, Stable π V → V ≠ ⊥ → V = ⊤) :
    ComplexConstituent Γ J.space := by
  constructor
  · rintro _ ⟨x,rfl⟩ γ hγ a
    exact J.left γ hγ x a
  · rintro _ ⟨x,rfl⟩
    exact J.smooth x
  · rintro g _ ⟨x,rfl⟩
    exact ⟨π g x,J.translate x g⟩
  · intro U le stable ne
    let V := U.comap J.forms
    have st : Stable π V := by
      intro g x hx
      change J.forms (π g x) ∈ U
      rw [J.translate]
      exact stable g _ hx
    obtain ⟨f,hf,nf⟩ := (Submodule.ne_bot_iff _).mp ne
    obtain ⟨x,rfl⟩ := le hf
    have full := ir V st ((Submodule.ne_bot_iff _).mpr ⟨x,hf,fun h => nf (by rw [h,map_zero])⟩)
    refine le_antisymm le ?_
    rintro _ ⟨y,rfl⟩
    exact show y ∈ V from by rw [full]; trivial
  intro fin
  let : Module.Finite ℂ J.forms.range := fin
  let : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply,RingHom.ext e.apply_symm_apply⟩
  let : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply,RingHom.ext e.symm_apply_apply⟩
  let : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let u := LinearEquiv.ofInjective J.forms J.inj
  exact inf (Module.Finite.of_surjective u.symm.toLinearMap u.symm.surjective)

theorem fixed_iff {x : X} {g : A} :
    π g x = x ↔ ∀ a, J.forms x (a*g) = J.forms x a := by
  simp only [← J.right,← funext_iff,J.inj.eq_iff]

theorem value_sum (x : X) (a : A) {ι : Type} [Fintype ι] (u : ι → A)
    {b : K} (eq : ∑ i, π (u i) x = b • x) :
    ∑ i, J.forms x (a * u i) = e b * J.forms x a := by
  have h := congrFun (congrArg J.forms eq) a
  simp only [map_sum,Finset.sum_apply,J.right,map_smulₛₗ,Pi.smul_apply,smul_eq_mul] at h
  exact h

theorem value_one (x : X) (a g : A) {b : K} (eq : π g x = b • x) :
    J.forms x (a*g) = e b * J.forms x a := by
  rw [← J.right,eq,map_smulₛₗ,Pi.smul_apply,smul_eq_mul]
  rfl

end Realization
end
end ACSP.ClassSet

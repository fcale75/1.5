import ACSP.BorelDegreeTwo

/-! # The metaplectic kernel as the kernel of restriction in H²

Restriction on cochains commutes with the inclusion of normalized
cochains. The comparison on the kernels therefore takes a relative
class to the same cocycle in ordinary Borel cohomology. -/
namespace ACSP.Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] (ρ : R →* G)

section
variable [MeasurableSpace G]

abbrev discreteH2 (R : Type) [Group R] := @borelH2 R _ ⊤

def restrictZ2 : borelZ2 G →+ @borelZ2 R _ ⊤ where
  toFun b := by
    let _ : MeasurableSpace R := ⊤
    have m : Measurable ρ := measurable_from_top
    exact ⟨fun p => b.val (ρ p.1,ρ p.2),
      b.property.1.comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd)),
      by intro x y z; dsimp only; rw [map_mul,map_mul]; exact b.property.2 _ _ _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrictH2 : borelH2 G →+ discreteH2 R :=
  QuotientAddGroup.map _ _ (restrictZ2 ρ) (by
    rintro b ⟨u,m,h⟩
    refine ⟨u ∘ ρ,measurable_from_top,fun x y => ?_⟩
    change b.val (ρ x,ρ y) = u (ρ x) + u (ρ y) - u (ρ (x*y))
    rw [map_mul,h])

theorem restrict_normalized (x : BorelKernel (1 : Unit →* G)) :
    restrictH2 ρ (normalizedEquiv x) =
      @normalizedEquiv R _ ⊤ (restrictRational ρ x) := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* G)) x
  rfl

theorem restrict_zero (x : BorelKernel (1 : Unit →* G)) :
    restrictH2 ρ (normalizedEquiv x) = 0 ↔ restrictRational ρ x = 0 := by
  rw [restrict_normalized]
  exact map_eq_zero_iff _ (@normalizedEquiv R _ ⊤).injective

def kernelNormalization : (restrictRational ρ).ker ≃+ (restrictH2 ρ).ker where
  toFun x := ⟨normalizedEquiv x.val,(restrict_zero ρ x.val).mpr x.property⟩
  invFun x := ⟨normalizedEquiv.symm x.val,(restrict_zero ρ _).mp (by
    rw [AddEquiv.apply_symm_apply]
    exact x.property)⟩
  left_inv x := Subtype.ext (normalizedEquiv.symm_apply_apply x.val)
  right_inv x := Subtype.ext (normalizedEquiv.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add normalizedEquiv x.val y.val)

def borelKernelEquiv : BorelKernel ρ ≃+ (restrictH2 ρ).ker :=
  (restrictionKernelEquiv ρ).trans (kernelNormalization ρ)

end

variable [TopologicalSpace G]
abbrev metaplecticKernel := (@restrictH2 R G _ _ ρ (borel G)).ker

def metaEquiv : MeasurableMeta ρ ≃+ metaplecticKernel ρ :=
  @borelKernelEquiv R G _ _ ρ (borel G)

end
end ACSP.Kernel

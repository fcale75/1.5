import ACSP.LocalMetaplectic

/-! # Restriction of Borel cohomology to rational points

Give the rational group the discrete measurable structure. A normalized
cocycle represents a class in the kernel precisely when its restriction
is the coboundary of an arbitrary function on the rational group. -/
namespace ACSP.Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] (ρ : R →* G)

section
variable [MeasurableSpace G]

abbrev rationalH2 (R : Type) [Group R] :=
  @BorelKernel Unit R _ _ 1 ⊤

def restrictRational : BorelKernel (1 : Unit →* G) →+ rationalH2 R := by
  let _ : MeasurableSpace R := ⊤
  exact restrictClass 1 ρ measurable_from_top

def forgetSplitting : BorelKernel ρ →+ BorelKernel (1 : Unit →* G) :=
  restrictClass ρ (MonoidHom.id G) measurable_id

theorem forget_injective : Function.Injective (forgetSplitting ρ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) z
  change (↑(restrictBorel ρ (MonoidHom.id G) measurable_id b) : BorelKernel (1 : Unit →* G)) = 0 →
    (↑b : BorelKernel ρ) = 0
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  rintro ⟨u,mu,h⟩
  exact ⟨u,mu,h⟩

theorem range_forget : (forgetSplitting ρ).range = (restrictRational ρ).ker := by
  let _ : MeasurableSpace R := ⊤
  ext z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* G)) z
  rw [AddMonoidHom.mem_ker]
  change _ ↔ (↑(restrictBorel (1 : Unit →* G) ρ measurable_from_top b) : rationalH2 R) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) y
    change (↑(restrictBorel ρ (MonoidHom.id G) measurable_id c) : BorelKernel (1 : Unit →* G)) =
      ↑b at hy
    obtain ⟨w,mw,hw⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hy
    obtain ⟨u,hu⟩ := c.property.2.2.2.2
    refine ⟨fun x => u x - w (ρ x),measurable_from_top,fun x y => ?_⟩
    have h : c.val (ρ x,ρ y) - b.val (ρ x,ρ y) = w (ρ x) + w (ρ y) - w (ρ x * ρ y) :=
      hw (ρ x) (ρ y)
    change b.val (ρ x,ρ y) = _
    dsimp only
    rw [map_mul,← sub_sub_cancel (c.val (ρ x,ρ y)) (b.val (ρ x,ρ y)),h,← hu]
    abel
  rintro ⟨u,_,hu⟩
  let c : borelCocycles ρ :=
    ⟨b.val,b.property.1,b.property.2.1,b.property.2.2.1,b.property.2.2.2.1,
      u,fun x y => (hu x y).symm⟩
  exact ⟨QuotientAddGroup.mk' (borelBoundaries ρ) c,rfl⟩

def restrictionKernelEquiv : BorelKernel ρ ≃+ (restrictRational ρ).ker := by
  rw [← range_forget]
  exact AddEquiv.ofBijective (forgetSplitting ρ).rangeRestrict
    ⟨fun _ _ h => forget_injective ρ (congrArg Subtype.val h),
      (forgetSplitting ρ).rangeRestrict_surjective⟩

end
end
end ACSP.Kernel

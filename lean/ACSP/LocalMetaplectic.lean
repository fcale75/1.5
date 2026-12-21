import ACSP.FactorCocycle

/-! # Restriction of relative Borel classes to a local group -/
namespace ACSP.Kernel
open ACSP.Detection Topology
noncomputable section
variable {R G L : Type} [Group R] [Group G] [Group L]

variable (ρ : R →* G)
section Measurable
variable [MeasurableSpace G] [MeasurableSpace L] (i : L →* G)

/-- The domain of the trivial homomorphism has one point, so there
is no condition on the local cohomology classes. -/
def restrictBorel (mi : Measurable i) : borelCocycles ρ →+ borelCocycles (1 : Unit →* L) where
  toFun b := ⟨fun z => b.val (i z.1,i z.2),
    b.property.1.comp ((mi.comp measurable_fst).prodMk (mi.comp measurable_snd)),
    fun x => by dsimp only; rw [map_one,b.property.2.1],
    fun x => by dsimp only; rw [map_one,b.property.2.2.1],
    fun x y z => by dsimp only; rw [map_mul,map_mul]; exact b.property.2.2.2.1 _ _ _,
    0,by simp [b.property.2.1]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrictClass (mi : Measurable i) : BorelKernel ρ →+ BorelKernel (1 : Unit →* L) :=
  QuotientAddGroup.map (borelBoundaries ρ) (borelBoundaries _) (restrictBorel ρ i mi) (by
    rintro b ⟨u,mu,h⟩
    refine ⟨u ∘ i,mu.comp mi,fun x y => ?_⟩
    change b.val (i x,i y) = u (i x) + u (i y) - u (i (x*y))
    rw [map_mul,h])

variable (v : Factor L G) [Group.IsPerfect L]

omit [MeasurableSpace L] in
theorem separate_factors (b : borelCocycles ρ)
    (u : L → Circle)
    (hu : ∀ x y, b.val (v.incl x,v.incl y) = u x + u y - u (x*y)) (x y : G) :
    let t := fun z => u (v.proj z) - b.val (v.outside z,v.incl (v.proj z))
    b.val (x,y) = b.val (v.outside x,v.outside y) + (t x + t y - t (x*y)) := by
  have away : v.proj (v.outside y) = 1 := by
    change v.proj (y * (v.incl (v.proj y))⁻¹) = 1
    rw [map_mul,map_inv,v.left,mul_inv_cancel]
  have part (z : G) : v.outside z * v.incl (v.proj z) = z := inv_mul_cancel_right _ _
  have c := b.property.2.2.2.1
  have h := product_cocycle b.val c (a := v.outside x) (z := v.incl (v.proj y))
    (v.apart (v.proj x) _ away) (commute_cocycle v b.val c _ away (v.proj x))
  rw [part,part,hu,← map_mul,← map_mul,← map_mul,← map_mul] at h
  dsimp only
  rw [h]
  abel

end Measurable

abbrev LocalH2 (L : Type) [Group L] [TopologicalSpace L] :=
  MeasurableMeta (1 : Unit →* L)

end
end ACSP.Kernel


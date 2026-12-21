import ACSP.BorelMetaplectic

/-! # Changing both the rational and adelic groups in the metaplectic kernel -/
namespace ACSP.Kernel
noncomputable section
variable {R S G L : Type} [Group R] [Group S] [Group G] [Group L]
    (ρ : R →* G) (δ : S →* L) (α : S ≃* R)
section
variable [MeasurableSpace G] [MeasurableSpace L] (e : L ≃* G) (m : Measurable e)
    (comm : ∀ x, e (δ x) = ρ (α x))

def changeCocycles (m : Measurable e) (comm : ∀ x, e (δ x) = ρ (α x)) :
    borelCocycles ρ →+ borelCocycles δ where
  toFun b := ⟨fun z => b.val (e z.1,e z.2),
    b.property.1.comp ((m.comp measurable_fst).prodMk (m.comp measurable_snd)),
    fun x => by dsimp only; rw [map_one,b.property.2.1],
    fun x => by dsimp only; rw [map_one,b.property.2.2.1],
    fun x y z => by dsimp only; rw [map_mul,map_mul]; exact b.property.2.2.2.1 _ _ _,
    by
      obtain ⟨t,ht⟩ := b.property.2.2.2.2
      refine ⟨t ∘ α,fun x y => ?_⟩
      simp only [Function.comp_apply,map_mul,ht,comm]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def changeClasses (m : Measurable e) (comm : ∀ x, e (δ x) = ρ (α x)) :
    BorelKernel ρ →+ BorelKernel δ :=
  QuotientAddGroup.map (borelBoundaries ρ) (borelBoundaries δ)
    (changeCocycles ρ δ α e m comm) (by
      rintro b ⟨u,mu,h⟩
      refine ⟨u ∘ e,mu.comp m,fun x y => ?_⟩
      change b.val (e x,e y) = u (e x) + u (e y) - u (e (x*y))
      rw [map_mul,h])

theorem change_inverse (m : Measurable e) (n : Measurable e.symm)
    (comm : ∀ x, e (δ x) = ρ (α x)) (back : ∀ x, e.symm (ρ x) = δ (α.symm x))
    (x : BorelKernel ρ) :
    changeClasses δ ρ α.symm e.symm n back (changeClasses ρ δ α e m comm x) = x := by
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries ρ) x
  apply congrArg (QuotientAddGroup.mk' (borelBoundaries ρ))
    (show changeCocycles δ ρ α.symm e.symm n back (changeCocycles ρ δ α e m comm b) = b from ?_)
  apply Subtype.ext
  funext z
  change b.val (e (e.symm z.1),e (e.symm z.2)) = b.val z
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]

end

variable [TopologicalSpace G] [TopologicalSpace L]

def changeMeasurable (e : L ≃ₜ* G) (comm : ∀ x, e (δ x) = ρ (α x)) :
    MeasurableMeta ρ ≃+ MeasurableMeta δ := by
  let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace L := borel L
  have back (x : R) : e.symm (ρ x) = δ (α.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply,comm,MulEquiv.apply_symm_apply]
  have m : Measurable e.toMulEquiv := e.continuous.borel_measurable
  have n : Measurable e.toMulEquiv.symm := e.symm.continuous.borel_measurable
  exact {
    toFun := changeClasses ρ δ α e.toMulEquiv m comm
    map_add' := map_add (changeClasses ρ δ α e.toMulEquiv m comm)
    invFun := changeClasses δ ρ α.symm e.toMulEquiv.symm n back
    left_inv := change_inverse ρ δ α e.toMulEquiv m n comm back
    right_inv := change_inverse δ ρ α.symm e.toMulEquiv.symm n m back comm }

end
end ACSP.Kernel

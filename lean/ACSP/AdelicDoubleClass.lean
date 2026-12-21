import ACSP.AdelicWordSum

/-! # An order-two metaplectic class from local cocycles -/
namespace ACSP.Kernel
noncomputable section
open Filter Relations CircleExtension
variable {ι R : Type} [Group R] {L : LocalGroups ι}

variable (D : LocalDouble L) (ρ : R →* L.H)

/-- A product of commutators lifting a relation has nontrivial value
at one place. This condition concerns only that local group. -/
def LocalDouble.detected : Prop :=
  ∃ v, ∃ w : relations (L.G v), wordSign (D.c v) (MonoidHom.id _) w.val.val ≠ 0

theorem wordSign_boundary {G : Type} [Group G] [TopologicalSpace G]
    (b : measurableCocycles G) (t : G → Circle)
    (h : ∀ x y, b.val (x,y) = t x + t y - t (x*y)) (w : relations G) :
    wordSign b (MonoidHom.id _) w.val.val = 0 := by
  let f := fun a => wordSign b (MonoidHom.id _) a - t (value G a)
  have add (x y) : f (x*y) = f x + f y := by
    unfold f
    rw [wordSign_mul,h,map_mul,MonoidHom.id_apply,MonoidHom.id_apply]
    abel
  let χ := MonoidHom.mk' (fun a => Multiplicative.ofAdd (f a))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  have zero : χ w.val.val = 1 := Abelianization.commutator_subset_ker χ w.val.property
  have ht : t 1 = 0 := by simpa [b.property.2.1] using (h 1 1).symm
  have e : f w.val.val = 0 := congrArg Multiplicative.toAdd zero
  unfold f at e
  rwa [show value G w.val.val = 1 from w.property,ht,sub_zero] at e

theorem LocalDouble.hasDoubleClass [Group.IsPerfect R] [Countable ι]
    (loc : D.detected) (zero : ∀ w : relations R, (∑ᶠ v, D.localWord ρ w.val.val v) = 0) :
    HasDoubleClass ρ := by
  let _ : MeasurableSpace L.H := borel L.H
  obtain ⟨t,ht⟩ := split_on_relations D.adelic ρ fun w =>
    (D.word_sum ρ w.val.val).trans (zero w)
  let b : borelCocycles ρ :=
    ⟨D.sum,D.adelic.property.1,D.adelic.property.2.1,D.adelic.property.2.2.1,D.identity,t,ht⟩
  refine ⟨QuotientAddGroup.mk' (borelBoundaries ρ) b,?_,?_⟩
  · intro h
    obtain ⟨u,_,hu⟩ := (QuotientAddGroup.eq_zero_iff (N := borelBoundaries ρ) b).mp h
    obtain ⟨v,w,ne⟩ := loc
    apply ne
    apply wordSign_boundary _ (u ∘ (L.factor v).incl) _ w
    intro x y
    simp only [Function.comp_apply,map_mul]
    exact (D.single v x y).symm.trans (hu _ _)
  have kill : b+b = 0 := Subtype.ext (funext fun p => D.sum_two p.1 p.2)
  rw [← map_add,kill,map_zero]

end
end ACSP.Kernel

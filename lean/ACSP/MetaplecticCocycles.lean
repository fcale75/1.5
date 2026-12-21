import ACSP.Transgression

/-! # Normalized cocycles and coboundaries with split rational restriction -/
namespace ACSP.Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] (ρ : R →* G)

def relativeCocycles (P : (G × G → Circle) → Prop)
    (zero : P 0) (plus : ∀ {a b}, P a → P b → P (a+b)) (neg : ∀ {a}, P a → P (-a)) :
    AddSubgroup (G × G → Circle) where
  carrier := {b | P b ∧ (∀ x, b (1,x) = 0) ∧ (∀ x, b (x,1) = 0) ∧
    (∀ x y z, b (x,y) + b (x*y,z) = b (y,z) + b (x,y*z)) ∧
    ∃ t : R → Circle, ∀ x y, t x + t y - t (x*y) = b (ρ x,ρ y)}
  zero_mem' := ⟨zero,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,0,by simp⟩
  add_mem' := by
    rintro b c ⟨cb,lb,rb,eb,t,ht⟩ ⟨cc,lc,rc,ec,s,hs⟩
    refine ⟨plus cb cc,by simp [lb,lc],by simp [rb,rc],?_,t+s,?_⟩
    · intro x y z
      simp only [Pi.add_apply]
      rw [add_add_add_comm,eb,ec,add_add_add_comm]
    intro x y
    simp only [Pi.add_apply,← ht,← hs]
    abel
  neg_mem' := by
    rintro b ⟨cb,lb,rb,eb,t,ht⟩
    refine ⟨neg cb,by simp [lb],by simp [rb],?_,-t,?_⟩
    · intro x y z
      simp only [Pi.neg_apply,← neg_add,eb]
    intro x y
    simp only [Pi.neg_apply,← ht]
    abel

def relativeBoundaries (Z : AddSubgroup (G × G → Circle)) (P : (G → Circle) → Prop)
    (zero : P 0) (plus : ∀ {a b}, P a → P b → P (a+b)) (neg : ∀ {a}, P a → P (-a)) :
    AddSubgroup Z where
  carrier := {b | ∃ u : G → Circle, P u ∧ ∀ x y, b.val (x,y) = u x + u y - u (x*y)}
  zero_mem' := ⟨0,zero,by simp⟩
  add_mem' := by
    rintro b c ⟨u,cu,hu⟩ ⟨v,cv,hv⟩
    refine ⟨u+v,plus cu cv,fun x y => ?_⟩
    change b.val (x,y) + c.val (x,y) = _
    simp only [hu,hv,Pi.add_apply]
    abel
  neg_mem' := by
    rintro b ⟨u,cu,hu⟩
    refine ⟨-u,neg cu,fun x y => ?_⟩
    change -(b.val (x,y)) = _
    simp only [hu,Pi.neg_apply]
    abel

theorem killed_by_two {M : Type} [AddCommGroup M] (size : Nat.card M = 2) (x : M) :
    x + x = 0 := by
  let : Finite M := Nat.finite_of_card_ne_zero (by rw [size]; decide)
  let := Fintype.ofFinite M
  have e : Fintype.card M = 2 := by rw [← Nat.card_eq_fintype_card,size]
  have h : Fintype.card M • x = 0 := card_nsmul_eq_zero
  rwa [e,two_smul] at h

variable [TopologicalSpace G]

abbrev splitCocycles := relativeCocycles ρ Continuous continuous_const Continuous.add Continuous.neg
abbrev boundaries := relativeBoundaries (splitCocycles ρ) Continuous
  continuous_const Continuous.add Continuous.neg

abbrev Meta := (splitCocycles ρ) ⧸ (boundaries ρ)

abbrev metaClass := QuotientAddGroup.mk' (boundaries ρ)

theorem twice_boundary (size : Nat.card (Meta ρ) = 2) (b : splitCocycles ρ) :
    ∃ u : G → Circle, Continuous u ∧ ∀ x y,
      b.val (x,y) + b.val (x,y) = u x + u y - u (x*y) := by
  have h := killed_by_two size (metaClass ρ b)
  rw [← map_add] at h
  exact (QuotientAddGroup.eq_zero_iff (N := boundaries ρ) (b+b)).mp h

end
end ACSP.Kernel

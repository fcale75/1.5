import ACSP.BorelRestrictionKernel

/-! # Degree two with trivial circle coefficients

Use Borel cochains, with the cocycle identity at every triple.
Subtracting the constant coboundary b(1,1) normalizes a representative.
No choices of representatives modulo null sets occur here. -/
namespace ACSP.Kernel
noncomputable section
variable {R G : Type} [Group R] [Group G] (ρ : R →* G)

variable [MeasurableSpace G]

def borelZ2 (G : Type) [Group G] [MeasurableSpace G] : AddSubgroup (G × G → Circle) where
  carrier := {b | Measurable b ∧ ∀ x y z, b (x,y) + b (x*y,z) = b (y,z) + b (x,y*z)}
  zero_mem' := ⟨measurable_const,fun _ _ _ => rfl⟩
  add_mem' := by
    rintro b c ⟨mb,hb⟩ ⟨mc,hc⟩
    refine ⟨mb.add mc,fun x y z => ?_⟩
    simp only [Pi.add_apply]
    rw [add_add_add_comm,hb,hc,add_add_add_comm]
  neg_mem' := by
    rintro b ⟨mb,hb⟩
    refine ⟨mb.neg,fun x y z => ?_⟩
    simp only [Pi.neg_apply,← neg_add,hb]

abbrev borelB2 (G : Type) [Group G] [MeasurableSpace G] :=
  relativeBoundaries (borelZ2 G) Measurable measurable_const Measurable.add Measurable.neg

abbrev borelH2 (G : Type) [Group G] [MeasurableSpace G] := (borelZ2 G) ⧸ (borelB2 G)

def inclNormalized : borelCocycles (1 : Unit →* G) →+ borelZ2 G where
  toFun b := ⟨b.val,b.property.1,b.property.2.2.2.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def inclClass : BorelKernel (1 : Unit →* G) →+ borelH2 G :=
  QuotientAddGroup.map _ _ inclNormalized (by
    rintro b ⟨u,m,h⟩
    exact ⟨u,m,h⟩)

theorem axes_constant (b : borelZ2 G) (x : G) :
    b.val (1,x) = b.val (1,1) ∧ b.val (x,1) = b.val (1,1) := by
  have l := b.property.2 1 1 x
  have r := b.property.2 x 1 1
  simp only [one_mul,mul_one,add_right_cancel_iff] at l r
  exact ⟨l.symm,r⟩

def normalizedBorel (b : borelZ2 G) : borelCocycles (1 : Unit →* G) :=
  ⟨fun p => b.val p - b.val (1,1),b.property.1.sub measurable_const,
    fun x => sub_eq_zero.mpr (axes_constant b x).1,
    fun x => sub_eq_zero.mpr (axes_constant b x).2,by
      intro x y z
      dsimp only
      rw [sub_add_sub_comm,b.property.2,sub_add_sub_comm],
    0,by simp⟩

theorem incl_bijective : Function.Bijective (inclClass (G := G)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelBoundaries (1 : Unit →* G)) z
    change (↑(inclNormalized b) : borelH2 G) = 0 → (↑b : BorelKernel (1 : Unit →* G)) = 0
    rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
    rintro ⟨u,m,h⟩
    exact ⟨u,m,h⟩
  intro z
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (borelB2 G) z
  refine ⟨QuotientAddGroup.mk' (borelBoundaries _) (normalizedBorel b),Eq.symm ?_⟩
  change (↑b : borelH2 G) = ↑(inclNormalized (normalizedBorel b))
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨fun _ => b.val (1,1),measurable_const,fun x y => ?_⟩
  change b.val (x,y) - (b.val (x,y) - b.val (1,1)) = _
  abel

def normalizedEquiv : BorelKernel (1 : Unit →* G) ≃+ borelH2 G :=
  AddEquiv.ofBijective inclClass incl_bijective

end
end ACSP.Kernel

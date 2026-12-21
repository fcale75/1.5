import ACSP.BorelMetaplectic

/-! # The central extension defined by an arbitrary measurable cocycle -/
namespace ACSP.Kernel
open scoped commutatorElement
noncomputable section
variable {G E : Type} [Group G] [Group E]

variable [MeasurableSpace G]

abbrev localCocycles (G : Type) [Group G] [MeasurableSpace G] :=
  borelCocycles (1 : Unit →* G)

structure CircleExtension (b : localCocycles G) where
  base : G
  coord : Circle

namespace CircleExtension
variable {b : localCocycles G}

@[ext] theorem ext {x y : CircleExtension b}
    (h : x.base = y.base) (e : x.coord = y.coord) : x = y := by
  cases x
  cases y
  congr

instance : One (CircleExtension b) := ⟨⟨1,0⟩⟩
instance : Mul (CircleExtension b) where
  mul x y := ⟨x.base*y.base,x.coord + y.coord - b.val (x.base,y.base)⟩
instance : Inv (CircleExtension b) where
  inv x := ⟨x.base⁻¹,b.val (x.base⁻¹,x.base) - x.coord⟩

instance : Group (CircleExtension b) where
  mul_assoc x y z := by
    apply ext (mul_assoc x.base y.base z.base)
    change x.coord + y.coord - b.val (x.base,y.base) + z.coord -
      b.val (x.base*y.base,z.base) = x.coord + (y.coord + z.coord - b.val (y.base,z.base)) -
      b.val (x.base,y.base*z.base)
    rw [sub_add_eq_add_sub,sub_sub,b.property.2.2.2.1,add_assoc,← add_sub_assoc,sub_sub]
  one_mul x := by
    apply ext (one_mul x.base)
    change 0 + x.coord - b.val (1,x.base) = x.coord
    rw [b.property.2.1,zero_add,sub_zero]
  mul_one x := by
    apply ext (mul_one x.base)
    change x.coord + 0 - b.val (x.base,1) = x.coord
    rw [b.property.2.2.1,add_zero,sub_zero]
  inv_mul_cancel x := by
    apply ext (inv_mul_cancel x.base)
    change b.val (x.base⁻¹,x.base) - x.coord + x.coord - b.val (x.base⁻¹,x.base) = 0
    rw [sub_add_cancel,sub_self]

def proj : CircleExtension b →* G where
  toFun := base
  map_one' := rfl
  map_mul' _ _ := rfl

theorem coord_mul (x y : CircleExtension b) :
    (x*y).coord = x.coord + y.coord - b.val (x.base,y.base) := rfl


theorem central (b : localCocycles G) : (proj (b := b)).ker ≤ Subgroup.center _ := by
  intro x hx
  change x.base = 1 at hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply ext
  · change y.base*x.base = x.base*y.base
    rw [hx,mul_one,one_mul]
  rw [coord_mul,coord_mul,hx,b.property.2.1,b.property.2.2.1,add_comm]

def section₀ (b : localCocycles G) (g : G) : CircleExtension b := ⟨g,0⟩

theorem projects (b : localCocycles G) (g : G) : proj (section₀ b g) = g := rfl

def pair (x : CircleExtension b) := (x.base,x.coord)

instance : MeasurableSpace (CircleExtension b) := MeasurableSpace.comap pair inferInstance

theorem measurable_base : Measurable (base (b := b)) :=
  measurable_fst.comp (comap_measurable pair)

theorem measurable_coord : Measurable (coord (b := b)) :=
  measurable_snd.comp (comap_measurable pair)

theorem measurable_section (b : localCocycles G) : Measurable (section₀ b) :=
  measurable_comap_iff.mpr (measurable_id.prodMk measurable_const)

instance [MeasurableMul₂ G] : MeasurableMul₂ (CircleExtension b) where
  measurable_mul := by
    have l : Measurable (fun z : CircleExtension b × CircleExtension b => z.1.base) :=
      measurable_base.comp measurable_fst
    have r : Measurable (fun z : CircleExtension b × CircleExtension b => z.2.base) :=
      measurable_base.comp measurable_snd
    apply measurable_comap_iff.mpr
    exact (l.mul r).prodMk (((measurable_coord.comp measurable_fst).add
      (measurable_coord.comp measurable_snd)).sub (b.property.1.comp (l.prodMk r)))

instance [MeasurableInv G] : MeasurableInv (CircleExtension b) where
  measurable_inv := measurable_comap_iff.mpr (measurable_base.inv.prodMk
    ((b.property.1.comp (measurable_base.inv.prodMk measurable_base)).sub measurable_coord))

theorem split_iff (b : localCocycles G) :
    b ∈ borelBoundaries (1 : Unit →* G) ↔
      ∃ s : G →* CircleExtension b, Measurable s ∧ ∀ x, proj (s x) = x := by
  constructor
  · rintro ⟨t,mt,ht⟩
    let s := MonoidHom.mk' (fun x => (⟨x,t x⟩ : CircleExtension b)) (by
      intro x y
      refine ext rfl ?_
      change t (x*y) = t x + t y - b.val (x,y)
      rw [ht,sub_sub_cancel])
    exact ⟨s,measurable_comap_iff.mpr (measurable_id.prodMk mt),fun _ => rfl⟩
  rintro ⟨s,ms,hs⟩
  refine ⟨coord ∘ s,measurable_coord.comp ms,fun x y => ?_⟩
  change ∀ z, (s z).base = z at hs
  dsimp only [Function.comp_apply]
  rw [map_mul,coord_mul,hs,hs,sub_sub_cancel]

end CircleExtension

end
end ACSP.Kernel


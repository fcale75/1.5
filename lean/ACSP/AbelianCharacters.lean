import ACSP.Vanishing

/-!
# Characters of the topological abelianization

The identification is linear over any discrete coefficient field.
It will be used to infer infinitude of the abelianization from an
infinite-dimensional subspace of characters.
-/
namespace ACSP.Kernel
noncomputable section
variable {C k : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [Field k]

def inflate (C k : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [Field k] :
    V (TopologicalAbelianization C) k →ₗ[k] V C k where
  toFun f := ⟨f.val ∘ q C,fun x y => by simp only [Function.comp_apply,map_mul,f.property.1],
    f.property.2.comp_continuous QuotientGroup.continuous_mk⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inflate_bijective : Function.Bijective (inflate C k) := by
  constructor
  · intro f g h
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := onto x
    exact congrArg (fun z : V C k => z.val y) h
  intro f
  let : TopologicalSpace (Multiplicative k) := ⊥
  let : DiscreteTopology (Multiplicative k) := ⟨rfl⟩
  let χ : C →* Multiplicative k := {
    toFun x := .ofAdd (f.val x)
    map_one' := congrArg Multiplicative.ofAdd (at_one f)
    map_mul' x y := congrArg Multiplicative.ofAdd (f.property.1 x y) }
  have ct : Continuous χ := (f.property.2.comp Multiplicative.ofAdd).continuous
  let g := descended χ ct
  refine ⟨⟨fun x => (g x).toAdd,fun x y => congrArg Multiplicative.toAdd (g.map_mul x y),?_⟩,rfl⟩
  exact (IsLocallyConstant.of_discrete Multiplicative.toAdd).comp_continuous (descended_continuous χ ct)

def onAb (C k : Type) [Group C] [TopologicalSpace C] [IsTopologicalGroup C] [Field k] :
    V C k ≃ₗ[k] V (TopologicalAbelianization C) k :=
  (LinearEquiv.ofBijective (inflate C k) inflate_bijective).symm

theorem onAb_apply (f : V C k) (c : C) : (onAb C k f).val (q C c) = f.val c :=
  congrArg (fun z : V C k => z.val c) ((onAb C k).symm_apply_apply f)

theorem infinite_ab {Y : Type} [AddCommGroup Y] [Module k Y]
    (F : Y →ₗ[k] V C k) (inj : Function.Injective F) (dim : ¬ Module.Finite k Y) :
    Infinite (Ab C) ∧ Infinite C := by
  have big : Infinite (TopologicalAbelianization C) := by
    constructor
    intro fin
    let L := (characters (TopologicalAbelianization C) k).subtype.comp
      ((onAb C k).toLinearMap.comp F)
    exact dim (Module.Finite.of_injective L
      (Subtype.val_injective.comp ((onAb C k).injective.comp inj)))
  exact ⟨big,Infinite.of_surjective (q C) onto⟩

end
end ACSP.Kernel

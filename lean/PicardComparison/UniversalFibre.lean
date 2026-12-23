import UniversalComparison

/-! # The comparison of parameter schemes preserves the classes on points -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap PicardSystem
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] (P : PicardFunctor)
    {X Y Z T : Over (Spec (CommRingCat.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "inc" y => prod.lift (𝟙 X) (toBase X ≫ y)

theorem pull_constant (y : pt ⟶ Y) (a : (P.pic Y.left).A) :
    P.pull (toBase X ≫ y).left a = 0 := by
  obtain ⟨M,l,rfl⟩ := (P.pic _).onto a
  let f := (toBase X ≫ y).left
  obtain ⟨U,hx,e,t⟩ := l (y.left (IsLocalRing.closedPoint k))
  have eq : f ⁻¹ᵁ U = ⊤ := top_unique fun z _ => by
    have h : f z = y.left (IsLocalRing.closedPoint k) :=
      congrArg y.left (Subsingleton.elim (X.hom z) (IsLocalRing.closedPoint k))
    change f z ∈ U
    rw [h]
    exact hx
  have ex : ∃ v, LocalFrameMap.FrameOn ((Scheme.Modules.pullback f).obj M) ⊤ v := by
    rw [← eq]
    exact ⟨_,inverseImage_frame f t⟩
  obtain ⟨v,hv⟩ := ex
  let N := (Scheme.Modules.pullback f).obj M
  have n : locallyFreeOne N := pullback_line_class f l
  obtain ⟨B,b,d,⟨T⟩⟩ := (P.pic _).tensor N N n n
  have := DeckValue.top_iso N
  have := DeckValue.top_iso B
  have i : Nonempty (N ≅ B) :=
    ⟨asIso (toOpen N ⊤) ≪≫ (T.atFrame hv).iso ≪≫ (asIso (toOpen B ⊤)).symm⟩
  rw [← P.pull_cl]
  apply add_left_cancel (a := (P.pic _).cl N n)
  rw [add_zero]
  exact d.symm.trans (((P.pic _).iso N B n b).mpr i).symm

variable {P} {a : (P.pic (X ⨯ Z).left).A} {b : (P.pic (X ⨯ Y).left).A}
    {f : Y ⟶ Z}

theorem representsAt.fibre (h : P.representsAt (X := X) a b f) (y : pt ⟶ Y) :
    P.pull (inc y).left b = P.pull (inc (y ≫ f)).left a := by
  obtain ⟨w,rfl⟩ := h
  have eq : (inc y) ≫ prod.map (𝟙 X) f = (inc (y ≫ f)) := by
    apply prod.hom_ext <;> simp
  rw [map_add,← P.pull_comp,← P.pull_comp,← Over.comp_left,← Over.comp_left,
    eq,prod.lift_snd,P.pull_constant,add_zero]

/-- Compare any universal family with the one in the given Picard products. -/
theorem universalAt.identify (h : P.universalAt (X := X) (Z := Z) a) (H : Poincare X) :
    ∃ i : Z ≅ H.parameter, ∀ y : pt ⟶ Z,
      P.pull (inc y).left a = P.pull (inc (y ≫ i.hom)).left (P.family H) := by
  obtain ⟨i,e⟩ := (P.universal_family H).compare h
  exact ⟨i,e.fibre⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
#print axioms ACSP.Inversion.ProjectivePair.Cech.PicardFunctor.universalAt.identify

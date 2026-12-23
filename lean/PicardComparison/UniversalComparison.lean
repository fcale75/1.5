import PicardClasses

/-! # Comparing two universal families modulo twists from the base -/
namespace ACSP.Inversion.ProjectivePair.Cech.PicardFunctor
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LocalFrameMap PicardSystem
noncomputable section
attribute [local instance] LineClassGroup.group
set_option maxHeartbeats 2000000
variable {k : Type} [Field k] (P : PicardFunctor)
    {X Y Z T : Over (Spec (CommRingCat.of k))}

def universalAt (a : (P.pic (X ⨯ Z).left).A) : Prop :=
  ∀ (Y : Over (Spec (CommRingCat.of k))) (m : (P.pic (X ⨯ Y).left).A),
    ∃! f : Y ⟶ Z, P.representsAt (X := X) a m f

def family (H : Poincare X) := (P.pic _).cl H.bundle H.line

theorem universal_family (H : Poincare X) :
    P.universalAt (X := X) (Z := H.parameter) (P.family H) := by
  intro Y m
  obtain ⟨B,b,⟨Q⟩⟩ := P.classes Y.left
  obtain ⟨C,c,⟨R⟩⟩ := P.classes (X ⨯ Y).left
  obtain ⟨M,l,rfl⟩ := (P.pic _).onto m
  obtain ⟨a,iso⟩ := R.onto M l
  rw [((P.pic _).iso _ _ l (R.line a)).mpr iso]
  have eq (f : Y ⟶ H.parameter) :=
    (classifies_iff_twist H.bundle H.line Q R a f).trans
      (P.representsAt_iff H.line (R.line a) f).symm
  obtain ⟨f,hf,u⟩ := H.universal Q R a
  exact ⟨f,(eq f).mp hf,fun g hg => u g ((eq g).mpr hg)⟩

theorem self (a : (P.pic (X ⨯ Z).left).A) :
    P.representsAt (X := X) a a (𝟙 Z) := by
  refine ⟨0,?_⟩
  rw [map_zero,add_zero,prod.map_id_id,Over.id_left,P.pull_id]

variable {P} {a : (P.pic (X ⨯ Z).left).A} {b : (P.pic (X ⨯ Y).left).A}
    {c : (P.pic (X ⨯ T).left).A} {f : Y ⟶ Z} {g : T ⟶ Y}

theorem representsAt.comp (h : P.representsAt (X := X) a b f)
    (r : P.representsAt (X := X) b c g) : P.representsAt (X := X) a c (g ≫ f) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,hw⟩ := r
  refine ⟨P.pull g.left v + w,?_⟩
  rw [hw,hv,map_add,map_add,add_assoc,← P.pull_comp,← P.pull_comp,← P.pull_comp,
    ← Over.comp_left,← Over.comp_left,← Over.comp_left,prod.map_map,Category.id_comp,prod.map_snd]

theorem universalAt.compare (h : P.universalAt (X := X) (Z := Z) a)
    (r : P.universalAt (X := X) (Z := Y) b) :
    ∃ i : Y ≅ Z, P.representsAt (X := X) a b i.hom := by
  obtain ⟨f,hf,_⟩ := h Y b
  obtain ⟨g,hg,_⟩ := r Z a
  exact ⟨⟨f,g,(r Y b).unique (hg.comp hf) (P.self _),
    (h Z a).unique (hf.comp hg) (P.self _)⟩,hf⟩

end
end ACSP.Inversion.ProjectivePair.Cech.PicardFunctor

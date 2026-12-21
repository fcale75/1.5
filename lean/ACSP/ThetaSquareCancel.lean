import ACSP.ThetaSquareComposite

/-! # Cancellation and the identity for compatible pairs of lifts -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

theorem left_cancel [IsIso t] [IsIso α] {h r : X ⟶ X} (e : h ≫ t = r)
    {x y : L ⟶ (pushforward h).obj P} (eq : overComp e α x = overComp e α y) :
    x = y := by
  have : (pushforward t).IsEquivalence := translation_equivalence t
  apply (pushforward t).map_injective
  apply (cancel_mono ((combineImages t e).hom.app P)).mp
  exact (cancel_epi α).mp eq

variable {t' u' l m : X ⟶ X} {α' : L ⟶ (pushforward t').obj L}
    {β' : P ⟶ (pushforward u').obj P}

theorem cancel [IsIso t] [IsIso α] (h : LiftSquare f a α β)
    (e : t' ≫ t = l) (w : u' ≫ u = m)
    (pair : LiftSquare f a (overComp e α α') (overComp w β β')) :
    LiftSquare f a α' β' := by
  obtain ⟨s,_⟩ := id h
  obtain ⟨sq,_⟩ := id pair
  have s' : u' ≫ f = f ≫ t' := by
    apply (cancel_mono t).mp
    rw [Category.assoc,Category.assoc,e,← s,← Category.assoc,w,sq]
  have r : (f ≫ t') ≫ t = f ≫ l := by rw [Category.assoc,e]
  have q : u' ≫ (f ≫ t) = f ≫ l := by rw [← Category.assoc,s',r]
  rw [over_iff rfl s']
  apply left_cancel (α := α) r
  rw [← overComp_assoc e rfl rfl r,← overComp_assoc rfl s' q r,
    (over_iff rfl s).mp h,overComp_assoc s w q sq]
  exact (over_iff rfl sq).mp pair

theorem identity :
    LiftSquare f a ((pushforwardId X).inv.app L) ((pushforwardId X).inv.app P) := by
  rw [over_iff (Category.comp_id f) (Category.id_comp f),overComp_id]
  have nat : (pushforwardId X).inv.app L ≫ (pushforward (𝟙 X)).map a =
      a ≫ (pushforwardId X).inv.app ((pushforward f).obj P) :=
    ((pushforwardId X).inv.naturality a).symm
  have eq : (pushforwardId X).inv.app ((pushforward f).obj P) ≫
      (combineImages (𝟙 X) (Category.comp_id f)).hom.app P = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Hom.comp_app,combine_app,Hom.id_app]
    change 𝟙 _ ≫ P.presheaf.map (𝟙 _) = 𝟙 _
    rw [Category.id_comp,P.presheaf.map_id]
  rw [overComp,← Category.assoc,nat,Category.assoc,eq]
  exact Category.comp_id a

end LiftSquare

end
end ACSP.Inversion.ProjectivePair.Cech


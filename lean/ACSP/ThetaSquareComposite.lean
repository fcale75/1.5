import ACSP.ThetaSquareIndependent

/-! # Compatible lifts form a multiplicatively closed relation -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {L P : X.Modules} {t u f d : X ⟶ X}
    {a : L ⟶ (pushforward f).obj P} {α : L ⟶ (pushforward t).obj L}
    {β : P ⟶ (pushforward u).obj P}

set_option maxHeartbeats 800000

namespace LiftSquare

theorem over_iff (e : f ≫ t = d) (w : u ≫ f = d) :
    LiftSquare f a α β ↔ overComp e α a = overComp w a β := by
  subst d
  have eq : (exchangePush w).hom.app P ≫ (combineImages t (rfl : f ≫ t = f ≫ t)).hom.app P =
      (combineImages f w).hom.app P := by
    apply Scheme.Modules.hom_ext
    intro U
    rw [Hom.comp_app,combine_app]
    change _ ≫ P.presheaf.map (𝟙 _) = _
    rw [P.presheaf.map_id]
    rfl
  have h : (a ≫ pushLift w β) ≫ (combineImages t (rfl : f ≫ t = f ≫ t)).hom.app P =
      overComp w a β := by rw [pushLift,Category.assoc,Category.assoc,eq]; rfl
  rw [← h,overComp,← Category.assoc,cancel_mono]
  exact ⟨fun ⟨_,x⟩ => x, fun x => ⟨w,x⟩⟩

variable {t' u' l m : X ⟶ X} {α' : L ⟶ (pushforward t').obj L}
    {β' : P ⟶ (pushforward u').obj P}

theorem compose (h : LiftSquare f a α β) (h' : LiftSquare f a α' β')
    (e : t' ≫ t = l) (w : u' ≫ u = m) :
    LiftSquare f a (overComp e α α') (overComp w β β') := by
  obtain ⟨s,_⟩ := id h
  obtain ⟨s',_⟩ := id h'
  have sq : m ≫ f = f ≫ l := by
    rw [← w,← e,Category.assoc,s,← Category.assoc,s',Category.assoc]
  have r : (f ≫ t') ≫ t = f ≫ l := by rw [Category.assoc,e]
  have q : u' ≫ (f ≫ t) = f ≫ l := by rw [← Category.assoc,s',r]
  rw [over_iff rfl sq,overComp_assoc e rfl rfl r,(over_iff rfl s').mp h',
    ← overComp_assoc rfl s' q r,(over_iff rfl s).mp h,
    overComp_assoc s w q sq]

end LiftSquare

end
end ACSP.Inversion.ProjectivePair.Cech


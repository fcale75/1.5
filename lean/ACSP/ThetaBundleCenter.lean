import ACSP.ThetaBundleGroup

/-! # Scalar automorphisms act centrally on the group of lifts -/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory Scheme.Modules
noncomputable section
variable {X : Scheme.{0}} {k K : Type} [Field k] [Group K]
    {p : X ⟶ Spec (CommRingCat.of k)} {L : X.Modules}

set_option maxHeartbeats 800000
namespace Motions
variable {D : Motions p K}

namespace Pair

def scaled (g : Pair D L) (c : kˣ) : Pair D L :=
  ⟨g.x,g.t,g.eq,scalarMap p L c.val ≫ g.lift,by
    have := g.invertible
    change IsIso ((PointImage.scalarIso p L c).hom ≫ _)
    infer_instance⟩

theorem scale_right (g : Pair D L) (c : kˣ) : g * scaled 1 c = scaled g c := by
  apply product_eq _ _ _ (mul_one g.x) (Category.comp_id g.t)
  have id := (LiftSquare.over_iff (Category.comp_id g.t) (Category.id_comp g.t)).mp
    (LiftSquare.identity (a := g.lift))
  rw [overComp_id] at id
  change overComp _ (scalarTheta L p c.val) g.lift = scalarMap p L c.val ≫ g.lift
  rw [scalarTheta,overComp,Category.assoc]
  exact congrArg (fun x => scalarMap p L c.val ≫ x) id

theorem scale_left (g : Pair D L) (c : kˣ) : scaled 1 c * g = scaled g c := by
  apply product_eq _ _ _ (one_mul g.x) (Category.id_comp g.t)
  have e := (LiftSquare.over_iff (Category.comp_id g.t) (Category.id_comp g.t)).mp
    (LiftSquare.diagonal g.over g.lift c.val)
  have id := (LiftSquare.over_iff (Category.comp_id g.t) (Category.id_comp g.t)).mp
    (LiftSquare.identity (a := g.lift))
  rw [overComp_id] at id
  change overComp _ g.lift (scalarTheta L p c.val) = scalarMap p L c.val ≫ g.lift
  rw [← e,scalarTheta,overComp,Category.assoc]
  exact congrArg (fun x => scalarMap p L c.val ≫ x) id

theorem mk_eq {x : K} {t : X ⟶ X} {e : t = D.move x}
    {a b : L ⟶ (pushforward t).obj L} {ha : IsIso a} {hb : IsIso b} (h : a = b) :
    (⟨x,t,e,a,ha⟩ : Pair D L) = ⟨x,t,e,b,hb⟩ := by subst b; rfl

theorem scale_one (g : Pair D L) : scaled g 1 = g := by
  have h : scalarMap p L (1 : kˣ).val = 𝟙 L := by
    ext U x
    change scalars p U 1 • x = x
    rw [map_one,one_smul]
  apply mk_eq (b := g.lift)
  rw [h,Category.id_comp]

theorem scale_mul (g : Pair D L) (c d : kˣ) : scaled (scaled g d) c = scaled g (c*d) := by
  have h : scalarMap p L c.val ≫ scalarMap p L d.val = scalarMap p L (c*d).val := by
    ext U x
    change scalars p U d.val • scalars p U c.val • x = scalars p U (c.val*d.val) • x
    rw [← mul_smul,← map_mul,mul_comm]
  apply mk_eq
  change scalarMap p L c.val ≫ scalarMap p L d.val ≫ g.lift = _
  rw [← Category.assoc,h]

def scalarsIn : kˣ →* Pair D L where
  toFun := scaled 1
  map_one' := scale_one _
  map_mul' c d := by rw [scale_left,scale_mul]

theorem central (c : kˣ) (g : Pair D L) : Commute (scalarsIn c) g :=
  (scale_left g c).trans (scale_right g c).symm

end Pair
end Motions

end
end ACSP.Inversion.ProjectivePair.Cech
